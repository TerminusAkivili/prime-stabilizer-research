/- Exact concentration from every one-qudit input that is not a
   Pauli eigenvector, in the unnormalized amplitude model. -/
import Collision
open PrimeFourier PrimeWitness DirectFilter Finset SquareGraph

namespace Chirp
noncomputable section
variable {p : ℕ} [Fact p.Prime]

/-- No nonidentity shift-clock Pauli has the input as an eigenvector.
    The eigenvalue may be any complex scalar. -/
def Magic (χ : AddChar (ZMod p) ℂ) (f : (ZMod p) → ℂ) :=
  f ≠ 0 ∧ ∀ (d k : (ZMod p)), (d,k) ≠ (0,0) →
    ∀ c : ℂ, ¬ ∀ y, f (y+d) = c * χ (y*k) * f y

variable (χ : AddChar (ZMod p) ℂ) (prim : χ.IsPrimitive)
include prim
theorem injective_four : Function.Injective (four χ) := by
  intro f g h
  funext y
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp
  rw [← inversion χ prim, ← inversion χ prim, h]

theorem preserve (f : (ZMod p) → ℂ) (hf : Magic χ f) (a : (ZMod p)) :
    NonPauli χ (vector χ f a) := by
  intro d hd k c he
  let g := squarePhase χ a f
  have e : (fun y => χ (y*d) * g y) = (fun y => c * g (y+ -k)) := by
    apply injective_four χ prim
    funext j
    rw [scaled,translate,neg_mul,neg_neg,mul_comm k,← mul_assoc]
    change _ = c*χ (j*k)*vector χ f a j
    rw [← he]
    unfold vector four
    apply sum_congr rfl
    intro y _
    rw [mul_add,AddChar.map_add_eq_mul,mul_assoc]
  have per (y : (ZMod p)) : χ (y*d) * (χ (y^2*a)*f y) =
      c * (χ ((y+ -k)^2*a)*f (y+ -k)) := congrFun e y
  obtain ⟨i,hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra! h
    exact hf.1 (funext h)
  have hc : c ≠ 0 := by
    rintro rfl
    have r := per i
    rw [zero_mul] at r
    exact mul_ne_zero (char_ne χ _) (mul_ne_zero (char_ne χ _) hi) r
  have hz : (-k,d+2*k*a) ≠ ((0:(ZMod p)),0) := by
    simp only [ne_eq,Prod.mk.injEq,neg_eq_zero]
    rintro ⟨rfl,hh⟩
    simp [hd] at hh
  apply hf.2 _ _ hz (c⁻¹*χ (-(k^2*a)))
  intro y
  have h1 : χ (y*d) * χ (y^2*a) =
      χ ((y+ -k)^2*a)*χ (-(k^2*a))*χ (y*(d+2*k*a)) := by
    simp only [← AddChar.map_add_eq_mul]
    congr 1
    ring
  apply mul_left_cancel₀ (mul_ne_zero hc (char_ne χ ((y+ -k)^2*a)))
  calc
    _ = χ (y*d) * (χ (y^2*a)*f y) := by rw [per,mul_assoc]
    _ = _ := by
      rw [← mul_assoc,h1]
      field_simp

omit prim
def menu (f : (ZMod p) → ℂ) (a : (ZMod p)) (k : (ZMod p) → (ZMod p)) (t : (ZMod p) → (ZMod p) → (ZMod p)) :=
  output ZMod.stdAddChar (binaryFilter ZMod.stdAddChar (vector ZMod.stdAddChar f a) k t)

theorem correct_all_branches (odd : p ≠ 2) (f : (ZMod p) → ℂ) (a : (ZMod p))
    (k : (ZMod p) → (ZMod p)) (t : (ZMod p) → (ZMod p) → (ZMod p)) (valid : ∀ r, k r ≠ 0) :
    ∃ c : ℂ, ∀ x z w, menu f a k t x z w = c * ZMod.stdAddChar (x*z*w) :=
  universal_safety odd _ _ _ valid

theorem one_qudit_concentration (odd : p ≠ 2) (f : (ZMod p) → ℂ)
    (magic : Magic ZMod.stdAddChar f) :
    ∃ (a : (ZMod p)) (k : (ZMod p) → (ZMod p)) (t : (ZMod p) → (ZMod p) → (ZMod p)) (c : ℂ),
      (∀ r, k r ≠ 0) ∧ c ≠ 0 ∧ ∀ x z w,
      menu f a k t x z w = c * ZMod.stdAddChar (x*z*w) := by
  have h : (2:(ZMod p)) ≠ 0 := by
    have nz : ((2:ℕ):(ZMod p)) ≠ 0 := fun h0 => odd
      ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff _ _).mp h0))
    simpa using nz
  obtain ⟨a,ha⟩ := large_support ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar p) f magic.1 h
  exact ⟨a,cubic_from_large_support odd _ ha
    (preserve _ (ZMod.isPrimitive_stdAddChar p) f magic a)⟩

end
end Chirp
