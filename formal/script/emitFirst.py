"""Find witnesses for equality in the signed flag inequalities.
Inputs: seven_bounds.csv only. No first-choice table or scores.
The proposed chart, subspaces and aborts are checked in Lean.
"""
from pathlib import Path
import csv,sys,itertools,functools
root=Path(__file__).resolve().parents[1]
rows=list(csv.DictReader(open(Path(sys.argv[1])/'data'/'seven_bounds.csv')))
def letters(g):
    x,z=g%128,g//128%128
    y=(x&z).bit_count()
    return x.bit_count()-y,y,z.bit_count()-y
def power(t,s):return (1+s+2*(t[0]+8*t[1]+64*t[2]))**7
def atom(g):return power(letters(g),g//16384)
def order(g):
    u={x%16384:x for x in g};l=[0]
    for x in sorted(u):
        if x not in l:l.extend([x^i for i in l])
    assert len(l)==len(u)==16
    return [u[k]for k in l]
Z=(0,0,0,0)
M={}
G=[]
for r in rows:
    gs=list(map(int,r['group'][1:].split('.')))
    if len(gs)==16:G.append(order(gs))
    k=sum(map(atom,gs))
    v=tuple(int(r[n]) for n in ('a','d','re','im'))
    assert M.setdefault(k,v)==v
def mat(k):return M.get(k,Z)
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def key(g,v,u=0):return sum(atom(x^(16384*(u>>i&1)))for i,x in enumerate(g)if v>>i&1)
full=65535
K=[sum(1<<j for j in range(16)if (j&i).bit_count()%2==0)for i in range(16)]
def parents(v):return sorted(set(v&k for k in K)-{v})
# For each fork, match the actual signed parent, not just its key.
# Select an attaining continuation recursively, switching charts only
# through an explicit site permutation.
routes={}
for i,g in enumerate(G):routes.setdefault(key(g,full),[]).append((i,full,None))
L=[full]
for _ in range(4):
    for i,g in enumerate(G):
        for v in L:
            for u in parents(v):
                a,b,c=key(g,v),key(g,v,u^v),key(g,u)
                if mat(c)!=Z and add(mat(a),mat(b))==mat(c):
                    routes.setdefault(c,[]).append((i,u,v))
    L=sorted({u for v in L for u in parents(v)})
P=[]
for p in itertools.permutations(range(7)):
    tab=[0]
    for j in p:tab.extend([k+(1<<j) for k in tab])
    P.append((sum(x*8**i for i,x in enumerate(p)),tab))
@functools.lru_cache(None)
def connect(src,dst):
    if len(src)!=len(dst):return
    s=set(dst)
    for m,q in P:
        if all((a//16384*16384+128*q[a//128%128]+q[a%128])in s for a in src):
            return m
def part(i,u,b):
    return tuple(sorted(x^(16384*(b>>j&1))for j,x in enumerate(G[i])if u>>j&1))
@functools.lru_cache(None)
def construct(h):
    k=sum(map(atom,h))
    if mat(k)==Z:return '.skip','.skip'
    for i,u,v in routes[k]:
        m=connect(part(i,u,0),h)
        if m is None:continue
        if v is None:return f'(.terminal {i})',f'(.leaf {m})'
        a,b=construct(part(i,v,0)),construct(part(i,v,v^u))
        if a and b:
            return f'(.split {i} {u} {v} {a[0]} {b[0]})',f'(.fork {m} {a[1]} {b[1]})'
    raise RuntimeError(f'no matching continuation: {h}')
fixed={}
for i,g in enumerate(G):
    ks=[key(g,full,full^b)for b in K]
    v=functools.reduce(add,map(mat,ks),Z)
    if v!=(32,32,0,0):continue
    plans=[construct(part(i,full,full^b)) for b in K]
    for a in g[1:]:
        fixed.setdefault(letters(a),(i,','.join(p[0]for p in plans),','.join(p[1]for p in plans)))
print('Distinct keys',len(M),'rows',len(rows),'positive fixed types',len(fixed))
assert len(fixed)==79
def start(t,s):
    x,y,z=t
    word=2**(x+y)-1+128*2**x*(2**(y+z)-1)+s*16384
    return construct((0,word))

types=[t for t in itertools.product(range(8),repeat=3) if 1<=sum(t)<=7]
with open(root/'lean'/'SevenFirstAudit.lean','w') as f:
    L=lambda *a:print(*a,file=f)
    L('''/- Plans for all 119 first-word types. Each plan specifies chart
indices, permutations and hyperplanes. Regenerate with emitFirst.py. -/
import SevenPaths
namespace SevenFirstAudit
open SevenAchieve SevenFirst SevenGame SevenPaths
set_option maxHeartbeats 0
set_option maxRecDepth 240000
''')
    for n,t in enumerate(types):
        (a,r),(b,q)=start(t,0),start(t,1)
        i,leaves,moves=fixed.get(t,(0,'',''))
        L(f'def c{n} : ProofData := ⟨{a},{b},{i},[{leaves}]⟩')
        L(f'def r{n} : Alignment := ⟨{r},{q},[{moves}]⟩')
        L(f'theorem ok{n} : checkAll {t} c{n} = true ∧ follows {t} c{n} r{n} = true := by decide +kernel')
    L('def rows : List Counts := ['+','.join(map(str,types))+']')
    L('''theorem exhaustive : types = rows := by decide +kernel
def Certified (t : Counts) := ∃ c, checkAll t c = true ∧ Fits t c

theorem step {t : Counts} {l : List Counts} {c : ProofData} {r : Alignment} (h : checkAll t c = true ∧ follows t c r = true)
    (k : ∀ u ∈ l, Certified u) : ∀ u ∈ t::l, Certified u := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hu
  · exact ⟨c,h.1,compatible h.2⟩
  · exact k _ hu

theorem every : ∀ t ∈ types, Certified t := by
  rw [exhaustive]
  unfold rows''')
    for n in range(119):L(f'  refine step ok{n} ?_')
    L('''  simp

theorem exact_bounds (t : Counts) (ht : t ∈ types)
    (x y : ℂ) (h : Complex.normSq x + Complex.normSq y = 1) :
    IsGreatest (SevenFirst.adaptive t x y) (target t * m3 x y / 96) ∧
    IsGreatest (prechosen t x y) (if available t then m3 x y/3 else 0) := by
  obtain ⟨_,hc,_⟩ := every t ht
  exact both hc x y h

#print axioms every
#print axioms exact_bounds
end SevenFirstAudit''')
