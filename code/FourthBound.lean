import Collision
open Chirp PrimeFourier Finset ComplexConjugate
namespace PauliMoment
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def pairs (f : (ZMod p) → ℂ) (h : (ZMod p)) := ∑ t, ‖f t‖^2 * ‖f (t+h)‖^2
def off (f : (ZMod p) → ℂ) := ∑ h ∈ univ.erase (0:(ZMod p)), pairs f h

theorem corr_bound (f : (ZMod p) → ℂ) (h : (ZMod p)) :
    ‖corr f h‖ ^ 2 ≤ p * pairs f h := by
  have e := sum_mul_sq_le_sq_mul_sq univ (fun _ : (ZMod p) => (1:ℝ))
    (fun t => ‖conj (f t)*f (t+h)‖)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa [pairs,ZMod.card,mul_pow] using e

theorem diagonal (f : (ZMod p) → ℂ) :
    ‖corr f 0‖^2 = (∑ i, (‖f i‖^2)^2) + off f := by
  have all : ∑ h, pairs f h = (size f)^2 := by
    unfold pairs
    rw [sum_comm]
    have tr (t : (ZMod p)) : ∑ h, ‖f (t+h)‖^2 = size f :=
      Equiv.sum_comp (Equiv.addLeft t) (fun h => ‖f h‖^2)
    simp only [← mul_sum,tr,← sum_mul]
    exact (sq (size f)).symm
  have e : pairs f 0 = ∑ i, (‖f i‖^2)^2 := by simp [pairs,← sq]
  have h := sum_erase_add univ (pairs f) (mem_univ 0)
  rw [all,e] at h
  rw [corr_zero,Complex.norm_real,Real.norm_eq_abs,sq_abs,← h,add_comm]
  rfl

/-- A fourth-moment bound. The coefficients of the row can have arbitrary
    phases. The proof uses Parseval on autocorrelations. -/
theorem row (f : (ZMod p) → ℂ) :
    ∑ s, (‖four ZMod.stdAddChar f s‖^2)^2 ≤
      p * ((∑ t, (‖f t‖^2)^2) + (p+1)*off f) := by
  have e := fourth_basis ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar p) f 0
  have h0 : squarePhase ZMod.stdAddChar 0 f = f := by ext x; simp [squarePhase]
  unfold vector at e
  rw [h0] at e
  rw [e,← sum_erase_add univ _ (mem_univ (0:(ZMod p))),diagonal]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h := sum_le_sum (s := univ.erase (0:(ZMod p)))
    (fun i _ => corr_bound f i)
  rw [← mul_sum] at h
  change _ ≤ (p:ℝ)*off f at h
  linarith

variable {I : Type} [Fintype I]

/-- Sum over any family of rows, e.g. the commuting pairs (j,u). -/
theorem averaged (f : I → (ZMod p) → ℂ) (D C : ℝ)
    (diag : (∑ i, ∑ t, (‖f i t‖^2)^2) ≤ D)
    (pair : ∀ t h : (ZMod p), h ≠ 0 → ∑ i, ‖f i t‖^2 * ‖f i (t+h)‖^2 ≤ C) :
    ∑ i, ∑ s, (‖four ZMod.stdAddChar (f i) s‖^2)^2 ≤
      p * (D + (p+1)*((p-1)*(p*C))) := by
  refine (sum_le_sum (s:=univ) (fun i _ => row (f i))).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply add_le_add diag
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold off pairs
  rw [sum_comm]
  have h : ∀ u ∈ univ.erase (0:(ZMod p)),
      (∑ i, ∑ t, ‖f i t‖^2 * ‖f i (t+u)‖^2) ≤ p * C := by
    intro u hu
    rw [sum_comm]
    simpa [ZMod.card] using sum_le_sum (s:=univ) (fun t _ => pair t u (mem_erase.mp hu).1)
  have e := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
    ZMod.card,Nat.cast_sub (Fact.out : p.Prime).one_le,Nat.cast_one] at e
  exact e

end
end PauliMoment

