import PlanarLaw
import PhaseCoordinates
open Real Finset
open scoped BigOperators
namespace Planar
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {h m : ℕ}

abbrev Controls (F : Type) (h : ℕ) := Fin h → F
abbrev Row (F : Type) (h : ℕ) := Controls F h × F
abbrev Code (F : Type) (h m : ℕ) := Fin m → Row F h

def eval (r : Row F h) (x : Controls F h) := FlatAnchor.dot r.1 x + r.2

omit [Fintype F] [DecidableEq F] in
theorem eval_add (r t : Row F h) (x : Controls F h) :
    eval (r+t) x = eval r x + eval t x := by
  simp [eval,FlatAnchor.dot,add_mul,sum_add_distrib]
  ring

omit [Fintype F] [DecidableEq F] in
theorem eval_diff (r : Row F h) (x y : Controls F h) :
    eval r x - eval r y = FlatAnchor.dot r.1 (x-y) := by
  simp [eval,FlatAnchor.dot,mul_sub,sum_sub_distrib]

omit [Fintype F] [DecidableEq F] in
theorem interpolate {x y : Controls F h} (hne : x ≠ y) (a b : F) :
    ∃ r : Row F h, eval r x = a ∧ eval r y = b := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  let w := (a-b)/(x i-y i)
  let c : Controls F h := Pi.single i w
  let r := (c,b-w*y i)
  have eq (z : Controls F h) : eval r z = w*z i+(b-w*y i) := by
    simp [eval,r,c,FlatAnchor.dot,Pi.single_apply,ite_mul]
  refine ⟨r,?_,by rw [eq]; ring⟩
  rw [eq]
  have e : w*(x i-y i) = a-b := div_mul_cancel₀ _ (sub_ne_zero.mpr hi)
  linear_combination e

omit [DecidableEq F] in
theorem uniform_row {x y : Controls F h} (hne : x ≠ y) (f : F → F → ℝ) :
    (𝔼 r : Row F h, f (eval r x) (eval r y)) = 𝔼 a, 𝔼 b, f a b := by
  have shift (a b : F) :
      (𝔼 r : Row F h, f (eval r x+a) (eval r y+b)) =
      (𝔼 r : Row F h, f (eval r x) (eval r y)) := by
    obtain ⟨t,rfl,rfl⟩ := interpolate hne a b
    exact Fintype.expect_equiv (Equiv.addRight t) _ _ (by intro r; simp [eval_add])
  have eq (r : Row F h) :
      (𝔼 a, 𝔼 b, f (eval r x+a) (eval r y+b)) = 𝔼 a, 𝔼 b, f a b := by
    exact Fintype.expect_equiv (Equiv.addLeft (eval r x)) _ _ (fun a => by
      exact Fintype.expect_equiv (Equiv.addLeft (eval r y)) _ _ (fun _ => rfl))
  calc
    _ = 𝔼 a, 𝔼 b, 𝔼 r : Row F h, f (eval r x+a) (eval r y+b) := by
      simp only [shift,Fintype.expect_const]
    _ = _ := by
      have step (a : F) : (𝔼 b, 𝔼 r : Row F h, f (eval r x+a) (eval r y+b)) =
          𝔼 r : Row F h, 𝔼 b, f (eval r x+a) (eval r y+b) := expect_comm _ _ _
      simp only [step]
      rw [expect_comm]
      simp only [eq,Fintype.expect_const]

def special (a : F) : Prop := a=1 ∨ a= -1
instance (a : F) : Decidable (special a) := by unfold special; infer_instance

def shears (c : Code F h m) (k : Controls F h) :=
  useful (fun r : Row F h => special (FlatAnchor.dot r.1 k)) c

theorem special_uniform (odd : (2:F) ≠ 0) :
    (𝔼 a : F, if special a then (1:ℝ) else 0) = 2/(Fintype.card F:ℝ) := by
  have e (a : F) : (if special a then (1:ℝ) else 0) =
      (if a=1 then 1 else 0)+(if a= -1 then 1 else 0) := by
    have neq : (1:F) ≠ -1 := by intro eq; apply odd; linear_combination eq
    by_cases h : a=1
    · simp [special,h,neq]
    · simp [special,h]
  rw [Fintype.expect_eq_sum_div_card]
  simp [e,sum_add_distrib]
  ring

theorem shear_law (odd : (2:F) ≠ 0) (k : Controls F h) (hk : k ≠ 0) :
    BinLaw m (2/(Fintype.card F:ℝ)) (fun c : Code F h m => (shears c k).card) := by
  apply independent
  have e := uniform_row hk (fun a b => if special (a-b) then (1:ℝ) else 0)
  simp only [eval_diff,sub_zero] at e
  rw [e,expect_comm]
  have step (b : F) : (𝔼 a, if special (a-b) then (1:ℝ) else 0) = 2/(Fintype.card F:ℝ) :=
    (Fintype.expect_equiv (Equiv.subRight b) _ _ (fun _ => rfl)).trans (special_uniform odd)
  simp only [step,Fintype.expect_const]

end
end Planar
#print axioms Planar.shear_law

