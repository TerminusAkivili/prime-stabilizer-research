"""Emit 30 labeled group charts and one proposed matrix potential. No edges."""
import csv
from pathlib import Path
root=Path(__file__).resolve().parents[1]
rows=list(csv.DictReader(open(root/'frozen/deposit/data/seven_bounds.csv')))
def atom(g):
    x=g%128
    z=g//128%128
    y=(x&z).bit_count()
    return (1+g//16384+2*(x.bit_count()-y+8*y+64*(z.bit_count()-y)))**7
def ordered(group):
    un={x%16384:x for x in group}
    u=[0]
    for a in sorted(un):
        if a not in u:u += [b^a for b in u]
    assert set(u)==set(un) and len(u)==16
    return [un[k] for k in u]
T={}
G=[]
for row in rows:
    g=list(map(int,row['group'][1:].split('.')))
    if len(g)==16:G.append(ordered(g))
    key=sum(map(atom,g))
    m=tuple(int(row[k])for k in ('a','d','re','im'))
    assert T.setdefault(key,m)==m
assert len(G)==30
nodes=0
def tree(x):
    global nodes
    if not x:return 'Table.empty'
    i=len(x)//2
    l=tree(x[:i])
    r=tree(x[i+1:])
    k,v=x[i]
    a='p'+str(nodes)
    L(f'def {a} : Table := .branch {l} {k} ⟨{",".join(map(str,v))}⟩ {r}')
    nodes+=1
    return a
with open(root/'lean/SevenFlagData.lean','w') as f:
    L=lambda *a: print(*a,file=f)
    L('/- Signed groups and proposed bounds. No flags or choices are inputs. -/')
    L('import SevenFlags\nnamespace SevenFlagData\nopen SevenFlags SevenGame')
    h=tree(sorted(T.items()))
    L(f'def table : Table := {h}')
    for i,g in enumerate(G):L(f'def g{i} : Labels := {g}')
    L('def groups : List Labels := ['+','.join(f'g{i}' for i in range(len(G)))+']')
    L('end SevenFlagData')
with open(root/'lean/SevenFlagAudit.lean','w') as f:
    L=lambda *a: print(*a,file=f)
    L('''/- Recompute every restriction and signed sibling of the 30 charts. -/
import SevenFlagData
namespace SevenFlagAudit
open SevenFlags SevenFlagData SevenGame
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem headstep {g : Labels} {gs : List Labels}
    (h : checkRow table g = true) (k : gs.all (checkRow table) = true) :
    (g :: gs).all (checkRow table) = true := by rw [List.all_cons,h,k]; rfl
''')
    for i in range(len(G)):
        L(f'theorem valid{i} : checkRow table g{i} = true := by decide +kernel')
    L('theorem all_valid : groups.all (checkRow table) = true := by\n  unfold groups')
    for i in range(len(G)):L(f'  refine headstep valid{i} ?_')
    L('''  rfl

theorem root : potential table 1 = M.scalar 48 := by decide +kernel

theorem upper (x y : ℂ) (h : Complex.normSq x + Complex.normSq y = 1) :
    (∀ p, SevenFlags.Run groups x y 1 p → factor x y * p / 16 ≤ m3 x y / 2) ∧
    (∀ g ∈ groups, ∀ p, Fixed groups x y (fixedKeys g) p →
      factor x y * p / 16 ≤ m3 x y / 3) :=
  two_bounds all_valid root x y h

#print axioms upper
end SevenFlagAudit''')
print('Terminal charts',len(G),'potential entries',nodes)
