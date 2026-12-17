import BinarySignal
open Finset RankTransfer AbelPauli ComplexConjugate
open scoped Classical BigOperators
namespace Binary
noncomputable section
local notation "B" => ZMod 2
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod 2) ℂ)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z] {f g : X → ℂ}

theorem four_term (t : modes f) (x y z : X) (e : t.val.1=x-z) :
    f x*f y=t.val.2 (y-z)*f (x+y-z)*f z := by
  obtain ⟨a,n,h⟩ := t.property
  have k (u : X) : t.val.2 u*f (u+t.val.1)=a*f u := congrFun h u
  have m := k z
  have l := k y
  rw [e,add_sub_cancel] at m
  rw [e,show y+(x-z)=x+y-z by abel] at l
  apply mul_left_cancel₀ (mul_ne_zero (dne t.val.2 z) n)
  have j : t.val.2 z*t.val.2 (y-z)=t.val.2 y := by
    rw [← AddChar.map_add_eq_mul,add_sub_cancel]
  calc
    _ = (t.val.2 z*f x)*(a*f y) := by ring
    _ = a*(t.val.2 z*t.val.2 (y-z))*f (x+y-z)*f z := by rw [j,m,← l];ring
    _ = _ := by ring

theorem triple_representation [Module (ZMod 2) X] (h : Ray f) :
    ∃ (q : Dual X) (r : ℂ),∀ x y z : X,
      f x*f y*f z=r*q z*(signal f (x-z) (y-z)*f (x+y-z)) := by
  obtain ⟨o,v⟩ := Function.ne_iff.mp h.1
  obtain ⟨q,c,d⟩ := square_ratio h o v
  refine ⟨q,c/volume f,fun x y z => ?_⟩
  by_cases a : x-z∈moves f
  case neg =>
    rw [off_left _ a,zero_mul,mul_zero]
    by_cases k : f z=0
    · simp [k]
    have r : f x=0 := Classical.byContradiction fun l => a (h.diff k l)
    simp [r]
  by_cases b : y-z∈moves f
  case neg =>
    rw [off_right h b,zero_mul,mul_zero]
    by_cases k : f z=0
    · simp [k]
    have r : f y=0 := Classical.byContradiction fun l => b (h.diff k l)
    simp [r]
  obtain ⟨u,l,m⟩ := a
  let t : modes f := ⟨u,l⟩
  have e : t.val.1=x-z := m
  have j := signal_at h t b
  rw [e] at j
  rw [four_term t _ _ _ e,j]
  by_cases k : f (x+y-z)=0
  · simp [k]
  have w : z-(x+y-z)∈moves f := by
    rw [show z-(x+y-z)= -((x-z)+(y-z)) by abel]
    exact (moves f).neg_mem ((moves f).add_mem ⟨u,l,m⟩ b)
  rw [mul_assoc _ (f z),← sq,d z (move_ne w k)]
  have n := volume_ne f
  field_simp

end
end Binary
#print axioms Binary.four_term
#print axioms Binary.triple_representation
