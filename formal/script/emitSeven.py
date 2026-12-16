"""Produce a kernel-computable game. Only order choices by comparison, never delete one."""
import json
from pathlib import Path
from functools import reduce
import itertools as it
p=Path(__file__).resolve().parents[1]
d=json.loads((p/'data/sevenDag.json').read_text())
s=d['scores']
def m(u):
    return '⟨'+','.join(map(str,u))+'⟩'
def both(p):
    return f'(.outcomes g{p[0]} g{p[1]})'
def adding(p):
    return tuple(x+y for x,y in zip(s[p[0]],s[p[1]]))
def choices(opts,target=None):
    if target is None:
        target=max(adding(w) for w in opts)
    def rank(w):return adding(w)!=tuple(target)
    assert not all(map(rank,opts))
    return reduce(lambda x,y:f'(.choose {x} {y})', [both(w) for w in sorted(opts,key=rank)])
o=['''/-
Generated from the two-child transition relation.  The matrix comparison
and exact optimization, including arbitrary real input amplitudes, are
checked by Lean.  The orbit enumeration yielding the relation is external.
-/
import SevenGame

namespace SevenTable
open SevenGame
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
''']
for i,(op,val) in enumerate(d['nodes']):
    rhs=f'.terminal {m(val)}' if op=='leaf' else choices(val,s[i])
    o.append(f'def g{i} : Game := {rhs}')
o += ['\n/-- The three counts retain the names of the axes. -/\nstructure Row where\n  x : Nat\n  y : Nat\n  z : Nat\n  adaptive : Game\n  fixedGame : Game\n']
fixed=sorted({tuple(map(tuple,row[2])) for row in d['first']})
for j,opts in enumerate(fixed):
    o.append(f'def f{j} : Game := {choices(opts)}')
union=sorted({tuple(w)for row in d['first'] for w in row[2]})
o.append(f'def fixedGame : Game := {choices(union)}')
o.append(f'def adaptive : Game := g{d["root"]}')
o.append('\ndef rows : List Row := [')
o.append(',\n'.join(f'  ⟨{x},{y},{z},{both(ch)},f{fixed.index(tuple(map(tuple,opts)))}⟩' for (x,y,z),ch,opts in d['first']))
o.append('  ]')
o.append('''
def Row.isTop (r : Row) : Bool :=
  [(0,0,7),(0,7,0),(7,0,0),(1,2,2),(2,1,2),(2,2,1),(2,2,2)].contains (r.x,r.y,r.z)

def Row.kind (r : Row) : Nat :=
  if check r.adaptive = some (.scalar 48) then 2
  else if check r.adaptive = some (.scalar 32) then 1 else 0

def Row.valid (r : Row) : Bool :=
  decide (check r.adaptive = some (.scalar (if r.kind = 2 then 48
    else if r.kind = 1 then 32 else 0)) ∧
    check r.fixedGame = some (.scalar (if r.kind = 0 then 0 else 32)) ∧
    (r.isTop = true ↔ r.kind = 2))

def allTypes : List (Nat × Nat × Nat) :=
  (List.range 8).flatMap fun i => (List.range (8-i)).flatMap fun j =>
    ((List.range (8-i-j)).filter fun k => i+j+k != 0).map (fun k => (i,j,k))

theorem all_types :
    rows.map (fun r => (r.x,r.y,r.z)) = allTypes ∧ rows.length = 119 := by
  decide +kernel

theorem table_valid : rows.all Row.valid = true := by decide +kernel

theorem multiplicities :
    (rows.filter (fun r => r.kind == 0)).length = 40 ∧
    (rows.filter (fun r => r.kind == 1)).length = 72 ∧
    (rows.filter (fun r => r.kind == 2)).length = 7 := by decide +kernel

theorem first_choice (r : Row) (hr : r ∈ rows) (a b : ℂ)
    (h : Complex.normSq a + Complex.normSq b = 1) :
    (r.isTop = true ↔ r.kind = 2) ∧
    IsGreatest (scaled a b r.adaptive)
      (((if r.kind = 2 then 48 else if r.kind = 1 then 32 else 0 : ℤ):ℝ) * m3 a b / 96) ∧
    IsGreatest (scaled a b r.fixedGame)
      (((if r.kind = 0 then 0 else 32 : ℤ):ℝ) * m3 a b / 96) := by
  have u := List.all_eq_true.mp table_valid r hr
  unfold Row.valid at u
  rw [decide_eq_true_eq] at u
  exact ⟨u.2.2,(optimum u.1 a b h).2,(optimum u.2.1 a b h).2⟩

theorem adaptive_check : check adaptive = some (.scalar 48) := by decide +kernel
theorem fixed_check : check fixedGame = some (.scalar 32) := by decide +kernel

/-- Universal attainability as a matrix, and pointwise optimality against
even randomized strategies on the encoded transition diagrams. -/
theorem seven_optima :
    Policy adaptive (.scalar 48) ∧ Policy fixedGame (.scalar 32) ∧
    ∀ a b : ℂ, Complex.normSq a + Complex.normSq b = 1 →
      IsGreatest (scaled a b adaptive) (m3 a b / 2) ∧
      IsGreatest (scaled a b fixedGame) (m3 a b / 3) := by
  refine ⟨(exact_policy adaptive_check).1,(exact_policy fixed_check).1,?_⟩
  intro a b h
  constructor
  · convert (optimum adaptive_check a b h).2 using 1
    norm_num
    ring
  · convert (optimum fixed_check a b h).2 using 1
    norm_num
    ring

#print axioms seven_optima
#print axioms first_choice
#print axioms all_types
#print axioms multiplicities
end SevenTable
''')
(p/'lean/SevenTable.lean').write_text('\n'.join(o))
