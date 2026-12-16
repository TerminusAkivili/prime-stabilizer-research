"""Extract only pivot masks, three free sites, affine slices and gates.
The coefficients and the nonzero weight choice are deliberately ignored.
"""
import csv,sys
from pathlib import Path
data=Path(sys.argv[1]).resolve()/'data'
out=Path(__file__).resolve().parents[1]/'lean'/'SevenSliceAudit.lean'
def rows(f):
    with open(data/(f+'.csv'),newline='') as v:return list(csv.DictReader(v))
order=[r['group'] for r in rows('seven_bounds') if len(r['group'][1:].split('.'))==16]
dec={r['group']:r for r in rows('seven_decoders')}
assert len(order)==len(dec)==30 and set(order)==set(dec)
def sites(s):return [int(i)-1 for i in s[1:].split('.')]
with out.open('w') as f:
    L=lambda *v:print(*v,file=f)
    L('''/- Check every supplied decoder on recomputed integer columns.
Regenerate with emitSlices.py. -/
import SevenSlices
namespace SevenSliceAudit
open SevenFlags SevenFlagData SevenSlices
set_option maxHeartbeats 0
set_option maxRecDepth 200000
''')
    for i,g in enumerate(order):
        r=dec[g]
        m=sum(2**k for k in sites(r['pivot']))
        free=sites(r['free'])
        inds=list(map(int,r['zero_slice'].split()))
        perm=list(map(int,r['affine'][1:]))
        par=list(map(int,r['diagonal'][1:]))
        mask={4:1,5:3}[int(r['support'])]
        L(f'def d{i} : Decoder := ⟨{m},{free},{inds},{perm},{par},{mask}⟩')
        L(f'theorem dec{i} : decodesAll g{i} d{i} = true := by decide +kernel')
    L('''
theorem step {g : Labels} {l : List Labels} {d : Decoder}
    (h : decodesAll g d = true) (k : ∀ u ∈ l, Solves u) :
    ∀ u ∈ g::l, Solves u := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hu
  · exact recover h
  · exact k _ hu

theorem all_groups : ∀ h ∈ groups, Solves h := by
  unfold groups''')
    for i in range(30):L(f'  refine step dec{i} ?_')
    L('  simp\n#print axioms all_groups\nend SevenSliceAudit')
