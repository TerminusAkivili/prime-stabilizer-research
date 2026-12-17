"""Compile from an empty directory and examine the kernel dependency graph.

Example: PROOF_JOBS=4 python3 parallel_audit.py /path/to/mathlib formal/lean code
Set PROOF_ROOTS="PaperStrange" for a single entry point and all its imports.
By default all source files are built, including earlier independent checks.
The source directories should be flat, with one Lean module per file.
Set PROOF_STATEMENTS=checks to compare the output of PaperStatements.lean
with the types in checks/statements.txt after the kernel dependency audit.
The final check includes compiler-generated theorem declarations, so the
reported count is not the number of mathematical results in the papers.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from functools import lru_cache
from threading import Lock
from tempfile import TemporaryDirectory
import hashlib,os,re,subprocess,sys,time
def invoke(args,cwd,env=None):
    p=subprocess.run(args,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if p.returncode:raise RuntimeError(f'{args[0]} returned {p.returncode}\n{p.stdout}')
    return p.stdout.strip()
if len(sys.argv)<3:raise SystemExit('Usage: python3 parallel_audit.py MATHLIB SRCDIR [SRCDIR ...]')
lib=Path(sys.argv[1]).resolve()
bin=invoke(['lake','env','which','lean'],lib)
paths=invoke(['lake','env','printenv','LEAN_PATH'],lib)
print(invoke([bin,'--version'],lib),flush=True)
print('mathlib',invoke(['git','rev-parse','HEAD'],lib),flush=True)
mods={}
for folder in sys.argv[2:]:
    fs=sorted(Path(folder).glob('*.lean'))
    if not fs:raise SystemExit(f'Empty source directory {folder}')
    for f in fs:
        if f.stem in mods:raise RuntimeError(f'Conflicting module {f.stem}')
        if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*',f.stem):raise RuntimeError(f'Unexpected module name {f.stem}')
        s=f.read_text()
        code=s
        # Avoid false positives such as "matrices admit rational ..." in prose.
        while True:
            cleaned=re.sub(r'/-(?:(?!/-|-/)[\s\S])*-/', ' ',code)
            if code == cleaned:break
            code=cleaned
        code=re.sub(r'--[^\n]*','',code)
        if re.search(r'\b(sorry|admit|native_decide|implemented_by|unsafe|run_tac|skipKernelTC)\b|^\s*(axiom|opaque)\s',code,re.M):
            raise RuntimeError(f'Flagged source {f.name}')
        mods[f.stem]=s
imports={name:[x for x in re.findall(r'^import\s+([A-Za-z0-9_]+)\s*$',src,re.M) if x in mods] for name,src in mods.items()}
order=[]
def visit(n,stack=()):
    if n in stack:raise RuntimeError(f'Cycle {stack}')
    if n in order:return
    for x in imports[n]:visit(x,stack+(n,))
    order.append(n)
roots=os.environ.get("PROOF_ROOTS","").split()
if roots:
    for n in roots:
        if n not in mods:raise SystemExit(f"Missing audit root {n}")
        visit(n)
    print("Selected transitive closure", *roots, flush=True)
    mods={n:mods[n] for n in order}
else:
    for n in mods:visit(n)
    print("Full audit of all sources",flush=True)
print('Source modules',len(mods),flush=True)
trace="""
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let files : List Name := [NAMES]
  let mut state : Lean.CollectAxioms.State := {}
  let mut total := 0
  for name in files do
    let some idx := env.getModuleIdx? name | throwError "missing {name}"
    let data := env.header.moduleData[idx.toNat]!
    let mut n := 0
    for d in data.constants do
      match d with
      | .thmInfo v =>
        n := n+1
        let (_,s) := ((Lean.CollectAxioms.collect v.name).run env).run state
        state := s
      | .axiomInfo v => throwError "declared an axiom {v.name}"
      | _ => pure ()
    total := total+n
    logInfo m!"module {name} theorem declarations {n}"
  logInfo m!"theorem declarations {total}, axioms {state.axioms}"
  for a in state.axioms do
    unless a == `propext || a == `Classical.choice || a == `Quot.sound do
      throwError "Unexpected axiom {a}"
"""
with TemporaryDirectory() as tmp:
    root=Path(tmp)
    env=dict(os.environ, LEAN_PATH=tmp+os.pathsep+paths)
    jobs=max(1,int(os.environ.get("PROOF_JOBS","3")))
    print("Concurrent Lean processes",jobs,flush=True)
    # Estimates only choose the order of ready jobs. Every source is compiled.
    def estimate(n):
        if n=="SevenThird":return 380
        if n.startswith("StrangeBatch"):return 210
        if n.startswith("FourPart") or n=="SevenSecond":return 130
        if re.match(r"SevenMoment\d",n):return 90
        if n=="SevenSliceAudit":return 70
        return 3
    @lru_cache(None)
    def rank(n):
        return estimate(n)+max([rank(m) for m in order if n in imports[m]]+[0])
    lock=Lock()
    def build(name):
        src=mods[name];sha=hashlib.sha256(src.encode()).hexdigest()
        with lock:print('SHA256',sha,name+'.lean',flush=True)
        (root/(name+'.lean')).write_text(src)
        start=time.monotonic()
        output=invoke([bin,'-j','1','-s','128000','-o',name+'.olean',name+'.lean'],root,env)
        if re.search(r'warning:|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|error:',output):
            raise RuntimeError(output)
        with lock:print('kernel checked',name,'time',round(time.monotonic()-start,2),'s',flush=True)
    remaining=set(order)
    ok=set()
    active={}
    started=time.monotonic()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while remaining or active:
            available=sorted((m for m in remaining if all(i in ok for i in imports[m])),
                             key=lambda m:(-rank(m),m))
            for name in available[:jobs-len(active)]:
                active[pool.submit(build,name)]=name
                remaining.remove(name)
            if not active:raise RuntimeError("No ready modules")
            done,_=wait(active,return_when=FIRST_COMPLETED)
            for fut in done:
                fut.result()
                ok.add(active.pop(fut))
    assert ok==set(order)
    print('All project sources compiled, importing all modules for a single audit',flush=True)
    body='import Lean\n'+''.join('import '+n+'\n' for n in order)
    body+=trace.replace('NAMES',','.join('`'+n for n in order))
    (root/'CheckProjectAxioms.lean').write_text(body)
    print(invoke([bin,'-j','1','-s','128000','CheckProjectAxioms.lean'],root,env),flush=True)
    if os.environ.get("PROOF_STATEMENTS"):
        source = Path(os.environ["PROOF_STATEMENTS"]).resolve()
        client = "PaperStatements.lean"
        (root / client).write_bytes((source / client).read_bytes())
        printed = invoke([bin, "-j", "1", "-s", "128000", client], root, env)
        expected = (source / "statements.txt").read_text().strip()
        if printed != expected:
            import difflib
            changes = difflib.unified_diff(expected.splitlines(), printed.splitlines(),
                                           fromfile="recorded", tofile="compiled", lineterm="")
            raise RuntimeError("Statement output differs\n" + "\n".join(changes))
        print("PASS PaperStatements.lean matched statements.txt", flush=True)
print("Wall seconds",round(time.monotonic()-started,2))
print('PASS',len(mods),'modules and the transitive dependencies of their theorem declarations')

