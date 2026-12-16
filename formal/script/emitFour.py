"""Obtain reduced 2nd-direction menus. No outcomes or payoffs are inputs.
Usage: python3 script/emitFour.py ../code
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
import flags
root=Path(__file__).resolve().parent.parent/'lean'
def axis(v):
    q=sum(x*3**i for i,x in enumerate(v[::2]))
    r=sum(x*3**i for i,x in enumerate(v[1::2]))
    p=next(i for i in range(len(v)) if v[i])//2
    return f'⟨{q},{r},{p}⟩'
def pre():
    return '''namespace FourSearch
open StrangePlan StrangeSmall
set_option maxRecDepth 200000
set_option maxHeartbeats 0
'''
rows=[(w,axis(v)) for w in range(1,5) for v in flags.seconds(4,w)[1]]
assert len(rows)==47
for part in range(8):
    with open(root/f'FourPart{part}.lean','w') as out:
        print('/- Regenerate with emitFour.py. Every last axis and all outcomes are checked. -/',file=out)
        print('import FourSearch\n'+pre(),file=out)
        for i in range(part*6,min(47,part*6+6)):
            w,d=rows[i]
            print(f'def d{i} : Axis := {d}\ntheorem check{i} : ok {w} d{i} = true := by decide +kernel',file=out)
        print('end FourSearch',file=out)
with open(root/'FourMenu.lean','w') as out:
    for i in range(8):print('import FourPart'+str(i),file=out)
    print(pre(),file=out)
    print('def menu : Nat → List Axis',file=out)
    for w in range(1,5):
        print(f'  | {w} => ['+','.join(f'd{i}' for i,(j,d) in enumerate(rows) if w==j)+']',file=out)
    print('  | _ => []\n',file=out)
    print('theorem every (w : Nat) : (menu w).all (ok w) = true := by\n  unfold menu\n  split',file=out)
    for w in range(1,5):
        checks=','.join(f'check{i}' for i,(j,d) in enumerate(rows) if w==j)
        print(f'  · simp only [List.all_cons,List.all_nil,{checks},Bool.and_self]',file=out)
    print('  · rfl\n#print axioms every\nend FourSearch',file=out)

with open(root/'FourCatalog.lean','w') as out:
    print('import FourTypes\nnamespace FourCatalog\nopen StrangePlan StrangeSmall FourTypes',file=out)
    print('set_option maxRecDepth 200000\nset_option maxHeartbeats 0\n',file=out)
    print('def choices : Nat → List Axis',file=out)
    for w in range(1,5):
        print(f'  | {w} => ['+','.join(d for j,d in rows if w==j)+']',file=out)
    print('  | _ => []\n',file=out)
    for w in range(1,5):
        print(f'theorem cover{w} : (directions 3).all (covers 4 {w} (choices {w})) = true := by decide +kernel',file=out)
    print('''
theorem reduction {w : Nat} (hw : 1 ≤ w) (hu : w ≤ 4) {d : Axis} (hd : d.valid 3) :
    ∃ e ∈ choices w, same 4 w d e := by
  have h : (directions 3).all (covers 4 w (choices w)) = true := by
    have cases : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact cover1
    · exact cover2
    · exact cover3
    · exact cover4
  exact cover_spec (List.all_eq_true.mp h d ((directions_spec _ _).2 hd))

#print axioms reduction
end FourCatalog''',file=out)
