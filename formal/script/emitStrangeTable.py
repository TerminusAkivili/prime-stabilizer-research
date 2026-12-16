"""Translate the unoptimized diagram to ordinary Lean syntax."""
import json
from pathlib import Path
p=Path(__file__).resolve().parents[1]
d=json.loads((p/'data/strangeDag.json').read_text())
pre='''/-
Unoptimized choice diagram of the reduced problem, one leaf coordinate per
Clifford orbit. The physical generation of its leaves and the symmetry
reduction are external. The five maxima are evaluated inside the kernel.
-/
import StrangeGame

namespace StrangeTable
open StrangeGame StrangePlan
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
'''
f=[pre]
def join(tag,kids):
    if len(kids)==1:return 't'+str(kids[0])
    i=len(kids)//2
    return f'(.{tag} {join(tag,kids[:i])} {join(tag,kids[i:])})'
A=[]
for j,(op,kids) in enumerate(d['nodes']):
    if op=='L':
        r,x,y=kids
        q=f'.pay {r} {x} {y}'
        A.append([r+x+y,r,x+y,x,y])
    else:
        assert all(i<j for i in kids)
        q=join('fork' if op=='S' else 'choose',kids)
        A.append(list(map(sum if op=='S' else max,zip(*(A[i]for i in kids)))))
    f.append(f'def t{j} : Tree := {q}')
f+=['','end StrangeTable']
(p/'lean/StrangeNodes.lean').write_text('\n'.join(f)+'\n')
b=[pre.replace('import StrangeGame','import StrangeNodes')]
tags=['flat','reflection','either','xi','conjugate']
records=[]
for n,(f,a,rows) in d['roots'].items():
    for t,i in [('fixed',f),('adaptive',a)]:
        key=t+n
        b+=[f'def {key} : Tree := t{i}',
           f'theorem {key}_values : values {key} = {A[i]} := by decide +kernel',
           f'theorem {key}_optimal :']
        b.append(' ∧\n'.join(f'    IsGreatest (Chances {n} .{g} {key}) ({v} / (6:ℝ)^{n})' for g,v in zip(tags,A[i]))+' := by')
        b.append(f'  exact_mod_cast five {n} {key} '+' '.join(map(str,A[i]))+f' {key}_values')
        b.append(f'#print axioms {key}_optimal\n')
        records.append((n,t,key,A[i]))
    if n=='6':
        for k,(x,y) in enumerate(rows):
            b.append(f'theorem first_weight_{k+1} : values t{x} = {A[x]} ∧ values t{y} = {A[y]} := by decide +kernel')
b.append('end StrangeTable')
(p/'lean/StrangeTable.lean').write_text('\n'.join(b)+'\n')

