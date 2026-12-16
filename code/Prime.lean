/-
  Algebraic certificates for Approximate stabilizer rank in odd prime dimension.
  Lean 4.29.1, mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6.
  Only the named lemmas are formalized. No formalization of tensor geometry,
  of the quantum operational model or of the asymptotic rank theorem is assumed.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Basic

namespace PrimeWitness

section Algebra
variable {K : Type*} [Field K]

def shear (t : K) (v : K × K) : K × K :=
  (v.1 + t * (v.1 + v.2), v.2 - t * (v.1 + v.2))

theorem shear_law (s t : K) (v : K × K) :
    shear t (shear s v) = shear (t+s) v := by
  apply Prod.ext <;> simp [shear] <;> ring

theorem shear_bell (x z j t : K) :
    shear t (j, x-j) = (j+t*x, x-(j+t*x)) ∧
    -(j*z) = -((j+t*x)*z) + t*x*z := by
  constructor
  · apply Prod.ext <;> simp [shear]
    ring
  · ring

theorem singular_side (t : K) :
    (1+t)*(1-t) = 0 ↔ t = -1 ∨ t = 1 := by
  rw [mul_eq_zero]
  constructor
  · rintro (h|h)
    · left; linear_combination h
    · right; linear_combination -h
  · rintro (rfl|rfl) <;> simp

theorem square_product (two : (2 : K) ≠ 0) (u v : K) :
    (u+v)/2 * ((u-v)/2) = (u^2-v^2)/4 := by
  have four : (4 : K) ≠ 0 := by
    have h := mul_ne_zero two two
    convert h using 2
    ring
  field_simp
  ring

theorem collision_injective (r s : K) (hrs : r ≠ s) :
    Function.Injective (fun a : K × K => (a.1+r*a.2, a.1+s*a.2)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  simp only [Prod.mk.injEq] at eq
  have e : (r-s)*(b-d) = 0 := by linear_combination eq.1 - eq.2
  have bd := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hrs))
  subst d
  have ac := add_right_cancel eq.1
  subst c
  rfl

theorem sign_swap (two : (2 : K) ≠ 0) (b x y : K) (hb : b^2-b=0) :
    let e := (1-2*b)*(x-y)
    (x-y)-(1-2*b)*e=0 ∧
    ((b=0 ∧ ((x+y+e)/2, (x+y-e)/2) = (x,y)) ∨
     (b=1 ∧ ((x+y+e)/2, (x+y-e)/2) = (y,x))) := by
  have q : b*(b-1)=0 := by linear_combination hb
  dsimp only
  rcases mul_eq_zero.mp q with h|h
  · subst b
    refine ⟨by ring, Or.inl ⟨rfl, ?_⟩⟩
    apply Prod.ext <;> dsimp <;> field_simp <;> ring
  · have h1 := sub_eq_zero.mp h
    subst b
    refine ⟨by ring, Or.inr ⟨rfl, ?_⟩⟩
    apply Prod.ext <;> dsimp <;> field_simp <;> ring

theorem one_hot_count (p k : ℕ) (hp : 1 < p) (hk : k ≤ p)
    (h : (k : ZMod p) = 1) : k = 1 := by
  have f : Fact (1 < p) := ⟨hp⟩
  have eq := congrArg (fun z : ZMod p => z.val) h
  change (k : ZMod p).val = (1 : ZMod p).val at eq
  rw [ZMod.val_natCast, ZMod.val_one] at eq
  rcases hk.eq_or_lt with hkp|hkp
  · simp [hkp] at eq
  · rwa [Nat.mod_eq_of_lt hkp] at eq

theorem root_bound (a b c : K) (h : a^2-a=c) (k : b^2-b=c) :
    b = a ∨ b = 1-a := by
  have e : (b-a)*(b-(1-a))=0 := by linear_combination k-h
  exact (mul_eq_zero.mp e).imp sub_eq_zero.mp sub_eq_zero.mp

end Algebra

section Residues
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def roots (x : K) : ℤ :=
  ((Finset.univ.filter fun y : K => y^2=x).card : ℤ)

theorem roots_formula (odd : ringChar K ≠ 2) (x : K) :
    roots x = quadraticChar K x + 1 := by
  simpa [roots, Set.toFinset_setOf] using quadraticChar_card_sqrts odd x

theorem two_or_zero (odd : ringChar K ≠ 2) (d t : K) (bad : ¬ IsSquare d) :
    let z := t^2-d
    (roots z = 2 ∧ roots (d*z) = 0) ∨ (roots z = 0 ∧ roots (d*z) = 2) := by
  dsimp only
  have nz : t^2-d ≠ 0 := sub_ne_zero.mpr (by
    intro h
    apply bad
    rw [← h]
    exact IsSquare.sq t)
  rw [roots_formula odd, roots_formula odd, map_mul,
      quadraticChar_neg_one_iff_not_isSquare.mpr bad]
  rcases quadraticChar_dichotomy nz with h|h <;> simp [h]

theorem at_most_two (odd : ringChar K ≠ 2) (x : K) : roots x ≤ 2 := by
  rw [roots_formula odd]
  by_cases hx : x = 0
  · simp [hx]
  rcases quadraticChar_dichotomy hx with h|h <;> simp [h]

end Residues


/- A related, more specialized peaked-amplitude filter. -/
section BlindFilter
open Finset
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

noncomputable def mask (χ g : K → ℂ) (x : K) : ℂ :=
  ∑ y : K, χ y * (g (y+x) * ∏ j ∈ univ.erase 0, g (y+j))

theorem shifted_product (g : K → ℂ) (y : K) :
    g y * (∏ j ∈ univ.erase 0, g (y+j)) = ∏ j, g j := by
  have e := Finset.mul_prod_erase Finset.univ (fun j : K => g (y+j))
    (Finset.mem_univ (0 : K))
  simp only [add_zero] at e
  rw [e]
  exact Equiv.prod_comp (Equiv.addLeft y) g

theorem mask_zero (χ g : K → ℂ) (hc : ∑ y, χ y = 0) : mask χ g 0 = 0 := by
  simp only [mask, add_zero, shifted_product, ← Finset.sum_mul, hc, zero_mul]

noncomputable def peaked (z : ℂ) (x : K) : ℂ := if x=0 then 1 else z

theorem mask_value (χ : K → ℂ) (hc : ∑ y, χ y = 0) (hc0 : χ 0 = 1)
    (z : ℂ) (hz : z ≠ 0) (x : K) (hx : x ≠ 0) :
    mask χ (peaked z) x =
      (∏ j : K, peaked z j) * ((z-1) + (z⁻¹-1)*χ (-x)) := by
  let P := ∏ j : K, peaked z j
  have each (y : K) :
      χ y * (peaked z (y+x) * ∏ j ∈ univ.erase 0, peaked z (y+j)) =
      χ y * P + (if y=0 then P*(z-1) else 0) +
          (if y= -x then P*((z⁻¹-1)*χ (-x)) else 0) := by
    have hn : peaked z y ≠ 0 := by
      unfold peaked
      split <;> simp [hz]
    have prod := shifted_product (peaked z) y
    have eq : (∏ j ∈ univ.erase 0, peaked z (y+j)) = P / peaked z y := by
      apply (eq_div_iff hn).mpr
      rwa [mul_comm]
    rw [eq]
    by_cases hy : y=0
    · subst y
      simp [peaked, hx, hc0]
      ring
    by_cases he : y= -x
    · subst y
      simp [peaked, neg_ne_zero.mpr hx]
      field_simp
      ring
    have hsum : y+x ≠ 0 := mt eq_neg_of_add_eq_zero_left he
    simp [peaked, hy, he, hsum]
    field_simp
    simp
  unfold mask
  simp only [each, Finset.sum_add_distrib, ← Finset.sum_mul, hc]
  simp [P]
  ring

theorem mask_nonzero (χ : K → ℂ) (hc : ∑ y, χ y = 0) (hc0 : χ 0 = 1)
    (hu : ∀ y, ‖χ y‖ = 1) (z : ℂ) (hz : z ≠ 0) (hz1 : ‖z‖ < 1)
    (x : K) (hx : x ≠ 0) : mask χ (peaked z) x ≠ 0 := by
  have ho : z ≠ 1 := by
    intro e
    simp [e] at hz1
  have hχ : z ≠ χ (-x) := by
    intro e
    rw [e, hu] at hz1
    exact (lt_irrefl _) hz1
  rw [mask_value χ hc hc0 z hz x hx]
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    unfold peaked
    split <;> simp [hz]
  · have he : z-1 + (z⁻¹-1)*χ (-x) = (z-1)*(z-χ (-x))/z := by
      field_simp
      ring
    rw [he]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr ho) (sub_ne_zero.mpr hχ)) hz

noncomputable def binary (χ g : K → ℂ) (x : K) : ℂ :=
  ∏ r ∈ (univ.erase (0 : K)).erase 1, mask χ g (x-r)

theorem binary_support (χ g : K → ℂ) (hc : ∑ y, χ y = 0)
    (x : K) (hn : binary χ g x ≠ 0) : x = 0 ∨ x = 1 := by
  by_contra nh
  have h0 : x ≠ 0 := fun h => nh (Or.inl h)
  have h1 : x ≠ 1 := fun h => nh (Or.inr h)
  unfold binary at hn
  have nz := Finset.prod_ne_zero_iff.mp hn x (by simp [h0,h1])
  simp only [sub_self, mask_zero χ g hc, ne_eq, not_true_eq_false] at nz

theorem binary_survival (χ : K → ℂ) (hc : ∑ y, χ y = 0) (hc0 : χ 0 = 1)
    (hu : ∀ y, ‖χ y‖ = 1) (z : ℂ) (hz : z ≠ 0) (hz1 : ‖z‖ < 1)
    (x : K) (hx : x = 0 ∨ x = 1) : binary χ (peaked z) x ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro r hr
  apply mask_nonzero χ hc hc0 hu z hz hz1
  apply sub_ne_zero.mpr
  intro he
  subst r
  rcases hx with h|h <;> simp [h] at hr

end BlindFilter

section DirectFilter
open Finset
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

noncomputable def direct (χ f : K → ℂ) (r : K) (t : K → K) (x : K) : ℂ :=
  ∑ y : K, χ y * ∏ j, f (y+j+t j*(x-r))

omit [DecidableEq K] in
theorem direct_vanishes (χ f : K → ℂ) (hc : ∑ y, χ y = 0)
    (r : K) (t : K → K) : direct χ f r t r = 0 := by
  have hp (y : K) : (∏ j, f (y+j)) = ∏ j, f j :=
    Equiv.prod_comp (Equiv.addLeft y) f
  simp only [direct, sub_self, mul_zero, add_zero, hp, ← Finset.sum_mul, hc, zero_mul]

noncomputable def directBinary (χ : K → K → ℂ) (f : K → ℂ)
    (t : K → K → K) (x : K) : ℂ :=
  ∏ r ∈ (univ.erase (0 : K)).erase 1, direct (χ r) f r (t r) x

theorem direct_support (χ : K → K → ℂ) (f : K → ℂ) (t : K → K → K)
    (hc : ∀ r, ∑ y, χ r y = 0) (x : K) (hn : directBinary χ f t x ≠ 0) :
    x = 0 ∨ x = 1 := by
  by_contra nh
  have h0 : x ≠ 0 := fun h => nh (Or.inl h)
  have h1 : x ≠ 1 := fun h => nh (Or.inr h)
  unfold directBinary at hn
  have nz := Finset.prod_ne_zero_iff.mp hn x (by simp [h0,h1])
  exact nz (direct_vanishes (χ x) f (hc x) x (t x))

end DirectFilter

section FullSupport
variable {K : Type*} [Field K]

theorem direct_values (j r u : K) (hr : r ≠ 0) :
    let t := (j-u)/r
    let τ := (r-1)/r
    j+t*(0-r)=u ∧ j+t*(1-r)=τ*u+(1-τ)*j := by
  dsimp only
  constructor <;> field_simp <;> ring

theorem prescribed_index (a b τ : K) (ht : τ ≠ 1) :
    τ*a+(1-τ)*((b-τ*a)/(1-τ))=b := by
  have h : 1-τ ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  field_simp
  ring

theorem transposition (τ : K) (ht : 1+τ ≠ 0) :
    let c := 1/(1+τ)
    let d := τ/(1+τ)
    c+d=1 ∧ τ*c+(1-τ)*0=d ∧ τ*d+(1-τ)*1=c := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem three_cycle :
    (-1:K)*1+(1-(-1))*0 = -1 ∧
    (-1:K)*(-1)+(1-(-1))*1 = 3 ∧
    (-1:K)*3+(1-(-1))*2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem reciprocal (A B x : ℂ) (hx : x^3=1) :
    (A+B*x)*(A^2-A*B*x+B^2*x^2) = A^3+B^3 := by
  linear_combination B^3 * hx

theorem mixed_ratio (f : K → ℂ) (hf : ∀ x, f x ≠ 0)
    (c d : K) (w : ℂ) (hw : w ≠ 0)
    (hc : ∀ y, f (y+c)*f (y+d)/(f y * f (y+c+d))=w) (y : K) :
    f (y+c+d)/f (y+c)=w⁻¹*(f (y+d)/f y) := by
  have h := (div_eq_iff (mul_ne_zero (hf y) (hf (y+c+d)))).mp (hc y)
  field_simp [hf y, hf (y+c)]
  linear_combination -h

end FullSupport


end PrimeWitness
