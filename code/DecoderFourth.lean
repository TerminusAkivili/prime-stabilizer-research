import DecoderVariance
import WeylScore
open Finset RankTransfer RegisterPath ComplexConjugate Fidelity
open scoped Classical
namespace Weyl.Decode
noncomputable section
attribute [local instance] Gauss.dualFinite
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [Fintype X]
    {f : ZMod p × X → ℂ}
open PrimeFourier


def fourth (f : F × X → ℂ) (z : Record p X) :=
  density f z ^ 4 * alpha p (normalize (out z.1 z.2 f))

theorem one_record (f : F × X → ℂ) (i : Dir p X) (b : F) :
    (∑ u, (‖four χ (row f (i,u)) b‖^2)^2) = Fintype.card X*fourth f (i,b) := by
  have e (g : X → ℂ) : (∑ u : Label p X, (‖(p:ℂ)*coeff g u‖^2)^2) =
      (p:ℝ)^4 * (Fintype.card X * alpha p g) := by
    unfold alpha energy
    rw [mul_div_cancel₀ _ (by positivity),Finset.mul_sum]
    refine sum_congr rfl (fun u _ => ?_)
    rw [norm_mul,Complex.norm_natCast]
    ring
  simp only [← row_eq,e]
  rw [normalized p (out i b f)]
  simp only [fourth,density]
  ring

theorem fourth_bound (odd : (2:F)≠0) (hf : mass f=1) :
    (∑ z, fourth f z) ≤ Fintype.card (Record p X) *
      (alpha p f + (1+(p:ℝ)^4)/Fintype.card X) := by
  have h := PauliMoment.averaged (row f) _ _ le_rfl (pair_bound odd hf)
  have t : (∑ z, ∑ b, (‖four χ (row f z) b‖^2)^2) =
      (Fintype.card X:ℝ) * (∑ z, fourth f z) := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type (f:=fourth f),Finset.mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [sum_comm,Finset.mul_sum]
    exact sum_congr rfl (fun b _ => one_record f i b)
  rw [t] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card X:ℝ))
  apply h.trans
  rw [mul_add]
  apply (add_le_add_left (diag odd hf) _).trans
  rw [mul_left_comm (Fintype.card X:ℝ),mul_add (Fintype.card X:ℝ),
    mul_div_cancel₀ _ (by positivity)]
  have l : (Fintype.card (Record p X):ℝ)=p^2*(Fintype.card X:ℝ)^2 := by
    rw [Fintype.card_prod,dir_card,ZMod.card]; push_cast; ring
  rw [l,dir_card]
  push_cast
  linarith [show 0 ≤ (p:ℝ)^4 * (Fintype.card X:ℝ)^2 by positivity]

theorem first_abs (odd : (2:F)≠0) (hf : mass f=1) :
    (∑ z, |density f z-1|) ≤ (Fintype.card (Record p X):ℝ) / Real.sqrt (Fintype.card X) := by
  have e := sum_mul_sq_le_sq_mul_sq univ (fun _ : Record p X => (1:ℝ))
    (fun z => |density f z-1|)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,sq_abs] at e
  have h := variance odd hf
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  apply (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) (Fintype.card X))).trans
  rw [mul_assoc,sq]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

end
end Weyl.Decode
#print axioms Weyl.Decode.fourth_bound
#print axioms Weyl.Decode.first_abs
