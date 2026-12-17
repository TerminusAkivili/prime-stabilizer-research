import TernaryAxes

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

def accepts (q : Aim) (k : ℕ) : Bool :=
  match q with
  | .any => k != 0
  | .ref => k == 1
  | .phase => k == 2 || k == 3
  | .pos => k == 2
  | .neg => k == 3
  | .other => k == 4

def points (q : Aim) (k : Fin r → V n) (s : W r) (x z : V n) :=
  if accepts q (test k s x z) then 3*(massIndex k s).toNat else 0

def terminalScore (q : Aim) (k : Fin r → V n) (s : W r) :=
  ((univ : Finset (V n × V n)).filter (fun y => Axes k y.1 y.2)).sup
    (fun y => points q k s y.1 y.2)

variable {k h : Fin r → V n} {P : Action n} {s t : W r}

theorem terminal_le (q : Aim) (g : Good k) (rel : Rel P k h s t) :
    terminalScore q k s≤terminalScore q h t := by
  apply Finset.sup_le
  rintro ⟨x,z⟩ h
  have d : Axes _ (P.op x) (P.op z) := (mem_filter.mp h).2.move rel g
  refine le_sup_of_le (b:=(P.op x,P.op z)) (mem_filter.mpr ⟨mem_univ _,d⟩) ?_
  simp only [points,test_move g rel,massIndex,wave_rel g rel,map_zero,le_refl]

def reward (n : ℕ) (q : Aim) : Objective n where
  last := terminalScore q
  rel g j a := le_antisymm (terminal_le q g a) (terminal_le q j (a.symm g))

theorem terminal_chart {u : Fin 2 → V n} (a : Chart k u) (q : Aim) (s : W r) :
    (reward n q).last k s=points q k s (u 0) (u 1) := by
  change terminalScore _ _ _=_
  apply le_antisymm
  · apply Finset.sup_le
    rintro ⟨x,z⟩ h
    have t : Axes k x z := (mem_filter.mp h).2
    simp [points,a.compare t s]
  · exact le_sup (f:=fun y : V n × V n => points q k s y.1 y.2)
      (b:=(u 0,u 1)) (mem_filter.mpr ⟨mem_univ _,a.axes⟩)

theorem pay_points (q : Aim) (m : ℕ) {a : ℕ} (h : a<4) :
    (if accepts q a then m else 0)=read q (give m a) := by
  interval_cases a <;> cases q <;> rfl

theorem Raw.results {m a b c d : ℤ} {x z : V n} (h : Raw k s x z m a b c d) :
    massIndex k s=m ∧ test k s x z=kind m a b c d := by
  have e : massIndex k s=m := by simp [massIndex,h.mass]
  refine ⟨e,?_⟩
  simp only [test,measure,e,spec,h.clock,h.shift,h.diag,h.anti,Int.floor_intCast]

theorem reward_ok (bound : n≤6) (q : Aim) : Compatible q (reward n q) := by
  intro r v e h s
  rw [terminal] at h
  have b : FitsFrame n r 2 v.f := ⟨by omega,by omega,(andB (andB h).1).1⟩
  obtain ⟨m,a,y,c,d,raw,lt,sc⟩ := read_leaf b s (allN_get (andB (andB h).1).2 (code_lt s))
  rw [terminal_chart b.chart,points,raw.results.2,raw.results.1,pay_points q _ lt,sc]
  rfl

theorem full_flags (bound : n≤6) (v : Node) (t : Verified n 0 v) (q : Aim)
    (e : n=d+1) : Correct (reward n q) q 0 d v :=
  t.sound (reward_ok bound q) bound (by omega)

end

end Ternary
#print axioms Ternary.reward_ok
#print axioms Ternary.full_flags
