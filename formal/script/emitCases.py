"""Split the finite checks into small claims to bound peak memory.
The Lean proofs check that the index lists cover the declared ranges.
"""
from pathlib import Path
import emitSieve as S
root=Path(__file__).resolve().parents[1]
with (root/'lean/SevenThird.lean').open('w') as o:
    print('import SevenHints\nnamespace SevenThird\nopen SevenSieve SevenHints\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000',file=o)
    for i in range(69):print(f'theorem result{i} : verify3 c{i} r{i} = true := by decide +kernel',file=o)
    print('#print axioms result68\nend SevenThird',file=o)
with (root/'lean/SevenSecond.lean').open('w') as o:
    L=lambda *a:print(*a,file=o)
    L('import SevenPairs\nnamespace SevenSecond\nopen SevenPairs SevenSieve SevenHints\nset_option maxHeartbeats 0\nset_option maxRecDepth 300000')
    rows=[]
    for a in range(16):
        start=0
        for b in range(a,16):
            count=sum(4 for c in range(b,16) for d in range(c,16) for t in (0,4,8,12,9) if S.row2(a,b,c,d,t))
            name=f'a{a}b{b}'
            vals=f'((t{a}.drop {start}).take {count})' if count else '[]'
            L(f'theorem {name} : Trials (trials {a} {b}) {vals} = true := by decide +kernel')
            rows.append((name,a,b,count))
            start+=count
    L('def index : List (ℕ × ℕ) := ['+','.join(f'({a},{b})'for _,a,b,_ in rows)+']')
    L('theorem cover : CoversList indices := by')
    L('  rw [show indices = index by decide +kernel]\n  unfold index')
    for name,*_ in rows:L('  refine SevenPairs.add '+name+' ?_')
    L('  intro q h\n  contradiction\n#print axioms cover\nend SevenSecond')
print('Largest signed batch',max(j for *_,j in rows),'total',sum(j for *_,j in rows))

