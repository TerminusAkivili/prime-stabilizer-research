import SynthTrace
import PolynomialSquares
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}

namespace Kron
variable (k : Kron L) {I : Type} [Fintype I]

def expand (a : I → L) : L →ₗ[ℚ] L :=
  ∑ i,(k.tr (a i)).smulRight (a i)

theorem expand_eq (a : I → L) (x : L) :
    k.expand a x=∑ i,k.tr (a i) x • a i := by
  simp [expand,LinearMap.sum_apply]

theorem expand_adj (a : I → L) (x y : L) :
    k.tr y (k.expand a x)=k.tr x (k.expand a y) := by
  rw [expand_eq,expand_eq,map_sum,map_sum]
  exact sum_congr rfl fun i _ => by
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,k.tr_symm y,k.tr_symm x,mul_comm]

theorem expand_more (a : I → L) (w : L) (nz : w≠0) :
    ∃ (J : Type) (_ : Fintype J) (b : J → L),
    ∀ y,k.expand b y=k.expand a y+(k.tr w y*(k.tr w w)⁻¹) • w := by
  obtain ⟨n,r,h⟩ := Slack.rational_weight _ (inv_nonneg.mpr (k.tr_pos w nz).le)
  refine ⟨I ⊕ Fin n,inferInstance,Sum.elim a (fun _ => r • w),fun y => ?_⟩
  rw [expand_eq,Fintype.sum_sum_type,expand_eq]
  simp only [Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,Fintype.card_fin]
  congr 1
  rw [k.tr_symm _ y,map_smul,k.tr_symm y,smul_eq_mul,smul_smul,
    ← Nat.cast_smul_eq_nsmul ℚ,smul_smul,h]
  congr 1
  ring

theorem finite_frame (s : Finset L) :
    ∃ (I : Type) (_ : Fintype I) (a : I → L),
      (∀ y,k.expand a (k.expand a y)=k.expand a y) ∧ (∀ y∈s,k.expand a y=y) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Empty,inferInstance,Empty.elim,by simp [expand],by simp⟩
  | @insert x s _ ih =>
    obtain ⟨I,_,a,d,e⟩ := ih
    let w := x - k.expand a x
    by_cases h : w=0
    · exact ⟨I,_,a,d,fun y g => by
        rcases mem_insert.mp g with rfl|m
        · exact (sub_eq_zero.mp h).symm
        exact e y m⟩
    have zero : k.expand a w=0 := by
      rw [show w=x-k.expand a x from rfl,map_sub,sub_eq_zero]
      exact (d x).symm
    obtain ⟨J,_,b,v⟩ := k.expand_more a w h
    have fix (y : L) (g : k.expand a y=y) : k.expand b y=y := by
      have r : k.tr w y = 0 := by
        rw [← g,k.expand_adj,zero,map_zero]
      rw [v,g,r,zero_mul,zero_smul,add_zero]
    have fw : k.expand b w=w := by
      rw [v,zero,mul_inv_cancel₀ (k.tr_pos w h).ne',one_smul,zero_add]
    have idem (y : L) : k.expand b (k.expand a y)=k.expand a y := by
      exact fix _ (d y)
    refine ⟨J,inferInstance,b,?_,?_⟩
    · intro y
      rw [v y,map_add,map_smul,idem,fw]
    intro y g
    rcases mem_insert.mp g with eq|m
    · subst y;have l := congrArg (k.expand b) (show w=x-k.expand a x from rfl)
      conv_rhs at l => rw [map_sub,idem]
      rw [fw] at l
      exact (sub_left_inj.mp l).symm
    exact fix _ (e y m)

theorem frame : ∃ (I : Type) (_ : Fintype I) (a : I → L),
    ∀ y,∑ i,k.tr (a i) y • a i=y := by
  letI := k.finite
  let b := Module.finBasis ℚ L
  obtain ⟨I,fi,a,_,ha⟩ := k.finite_frame (univ.image b)
  have e : k.expand a=LinearMap.id := b.ext (fun i => ha _ (mem_image_of_mem _ (mem_univ i)))
  exact ⟨I,fi,a,fun y => by rw [← expand_eq,e,LinearMap.id_apply]⟩

end Kron

end
end Synthesis
#print axioms Synthesis.Kron.frame
