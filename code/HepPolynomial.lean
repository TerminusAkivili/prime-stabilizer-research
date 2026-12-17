import HepDicke
import HepCCZ

namespace Heptad
open Finset RankTransfer ComplexConjugate AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open SevenBits (bit wt pm)
open SevenFlags (Labels phase)
open scoped Classical BigOperators
noncomputable section
variable {n i j a b c d r u v w : ℕ}
variable {x y : ℂ} {ψ : Inp} {f g : Reg → ℂ} {s t : Code Reg}
   {A : Op Reg Out} {l m : Labels}

open SevenLinear (column F)
open SevenUniversal (Coeff universal preserves)
open SevenBits (cczSign)

theorem input_decomp (x y : ℂ) :
    input x y= ∑ i ∈ range 8,(x^(7-i)*y^i) • D i := by
  funext z
  have h : count z<8 := Nat.lt_succ_of_le (count_le z)
  simp only [input,product,single_zero,single_one,sum_apply,D,Pi.smul_apply,smul_eq_mul,
    mul_ite,mul_one,mul_zero,sum_ite_eq,mem_range,if_pos h]

theorem expand {M : Type} (A : (Reg → ℂ) →ₗ[ℂ] (M → ℂ)) (x y : ℂ) (z : M) :
    A (input x y) z=SevenLinear.column (fun j => A (D j) z) x y := by
  rw [input_decomp,map_sum]
  norm_num only [sum_apply,Finset.sum_range_succ,sum_range_zero,map_smul,Pi.smul_apply,
    smul_eq_mul,SevenLinear.column]
  ring

def coeffs (A : Op Reg Out) : Coeff := fun w j => A (D j) (bin 3 w)

theorem at_word (A : Op Reg Out) (x y : ℂ) (w : ℕ) :
    SevenLinear.column (coeffs A w) x y=A (input x y) (bin 3 w) := (expand A _ _ _).symm

theorem mass_coeffs (A : Op Reg Out) (x y : ℂ) :
    (∑ w ∈ range 8,Complex.normSq (SevenLinear.column (coeffs A w) x y))=mass (A (input x y)) := by
  rw [mass,wire_sum]
  simp only [at_word,Complex.normSq_eq_norm_sq];rfl

theorem universal_line (h : universal (coeffs A)) (x y : ℂ) :
    ∃ c : ℂ,A (input x y)=c • ccz := by
  refine ⟨SevenLinear.column (coeffs A 0) x y,?_⟩
  funext t
  obtain ⟨w,e,rfl⟩ := onto t
  rw [Pi.smul_apply,smul_eq_mul,ccz_at,mul_comm,← SevenUniversal.all_ratios h _ _ w e,at_word]

theorem safe_preserves (a : Safe A) : preserves (coeffs A) := by
  intro x y h
  simp only [at_word]
  by_cases t : A (input x y)=0
  · exact ⟨1,by decide,by decide,0,by simp [t]⟩
  have n : single x y≠0 := by
    intro e
    apply t
    rw [input,e,show copies 7 (0:Inp)=0 by funext i;simp [copies],map_zero]
  have u : Ray (single x y) := by
    by_contra z;exact ((magic n).mpr z) h
  exact ray_eigen (a.on_vec (u.power (Fin 7)) t)

theorem live_columns (a : Safe A) (h : universal (coeffs A)) (x y : ℂ) :
    A (input x y)=F x y • (x • A (D 1)+y • A (D 2)) := by
  funext w
  obtain ⟨w,e,rfl⟩ := onto w
  rw [← at_word,SevenLinear.factorization (SevenUniversal.six_zero h (safe_preserves a) _ e)]
  rfl

end

end Heptad
#print axioms Heptad.expand
#print axioms Heptad.safe_preserves
#print axioms Heptad.live_columns
