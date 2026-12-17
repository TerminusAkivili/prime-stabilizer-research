import RealEigen
import CommonVector
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}

open Matrix Catalytic
namespace Sites
variable {I : Type} [Fintype I] [DecidableEq I] (d : I → Type)
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]

theorem action (i : I) (A : Matrix (d i) (d i) ℂ)
    (u : Register d → ℂ) (x : Register d) :
    (Catalytic.place d i A *ᵥ u) x=∑ a,A (x i) a*u (Function.update x i a) := by
  let f (a : d i) : Register d := Function.update x i a
  have h : Function.Injective f := fun a b e => by simpa [f] using congrFun e i
  symm
  apply Fintype.sum_of_injective f h
  · intro y n
    have e : ¬∀ j,j≠i → y j=x j := by
      intro c
      apply n
      refine ⟨y i,?_⟩
      funext j
      by_cases b : j=i
      · subst j;simp [f]
      · rw [show f (y i) j=x j from Function.update_of_ne b _ _,c j b]
    simp [Catalytic.place,e]
  intro a
  have r : ∀ j,j≠i → f a j=x j := fun _ b => Function.update_of_ne b _ _
  simp only [Catalytic.place,Matrix.of_apply,if_pos r]
  simp [f]

theorem commute (A : ∀ i,Matrix (d i) (d i) ℂ) (i j : I) :
    Commute (Catalytic.place d i (A i)) (Catalytic.place d j (A j)) := by
  by_cases e : i=j
  · subst j;exact Commute.refl _
  apply Matrix.mulVec_injective
  funext u x
  rw [← mulVec_mulVec,← mulVec_mulVec]
  simp only [action,Function.update_of_ne e,Function.update_of_ne (Ne.symm e),mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    rw [Function.update_comm e,mul_left_comm]

omit [∀ i, Fintype (d i)] in
theorem entries (i : I) {A : Matrix (d i) (d i) ℂ} (h : InRing p A) :
    InRing p (Catalytic.place d i A) := by
  intro x y
  rw [Catalytic.place,Matrix.of_apply];split
  · exact h _ _
  · exact (ringP p).zero_mem

end Sites

end
end Synthesis
#print axioms Synthesis.Sites.action
#print axioms Synthesis.Sites.commute
