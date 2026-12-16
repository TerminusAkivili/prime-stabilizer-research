/- Fidelity transfer under complete finite instruments.
   The input and output families of admissible (unnormalized) summands
   are arbitrary. They may include entangled states. -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Finset ComplexConjugate

namespace RankTransfer
noncomputable section
variable {I K J : Type} [Fintype I] [Fintype K] [Fintype J]

def bracket (u v : I → ℂ) := ∑ i, conj (u i) * v i
def mass (v : I → ℂ) : ℝ := ∑ i, ‖v i‖^2

theorem mass_nonneg (v : I → ℂ) : 0 ≤ mass v :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem mass_re (v : I → ℂ) : mass v = (bracket v v).re := by
  simp [mass,bracket,Complex.re_sum,Complex.sq_norm,Complex.normSq_apply,
        Complex.mul_re, mul_comm]

/-- A complete instrument. Different records may end on spaces of
    different dimensions. No assumption that the maps are isometries. -/
structure Instrument (I J : Type) [Fintype I] [Fintype J]
    (O : J → Type) [∀ j, Fintype (O j)] where
  op : (j : J) → (I → ℂ) →ₗ[ℂ] (O j → ℂ)
  complete : ∀ x y, bracket x y = ∑ j, bracket (op j x) (op j y)

variable {O : J → Type} [∀ j, Fintype (O j)]

theorem conserves (M : Instrument I J O) (x : I → ℂ) :
    ∑ j, mass (M.op j x) = mass x := by
  simp only [mass_re]
  rw [M.complete,Complex.re_sum]

theorem weighted_square (u : J → ℂ) (P Q : J → ℝ)
    (hp : ∀ j, 0 ≤ P j) (hq : ∀ j, 0 ≤ Q j)
    (h : ∀ j, ‖u j‖^2 ≤ P j * Q j) :
    ‖∑ j, u j‖^2 ≤ (∑ j, P j) * (∑ j, Q j) := by
  have e : ‖∑ j, u j‖ ≤ Real.sqrt (∑ j, P j) * Real.sqrt (∑ j, Q j) := by
    apply (norm_sum_le _ _).trans
    refine le_trans (sum_le_sum ?_) (Real.sum_sqrt_mul_sqrt_le univ hp hq)
    intro j _
    rw [← Real.sqrt_mul (hp j)]
    exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg (hp j) (hq j))).mpr (h j)
  have := pow_le_pow_left₀ (norm_nonneg _) e 2
  rwa [mul_pow, Real.sq_sqrt (sum_nonneg (fun i _ => hp i)),
       Real.sq_sqrt (sum_nonneg (fun i _ => hq i))] at this

def Decomposes (A : Set (I → ℂ)) (K : Type) [Fintype K] (v : I → ℂ) :=
  ∃ g : K → I → ℂ, (∀ k, g k ∈ A) ∧ ∑ k, g k = v

/-- Local bound on an output. It is homogeneous in both arguments. -/
def Estimate (A : Set (I → ℂ)) (x : I → ℂ) (w : ℝ) : Prop :=
  ∀ (K : Type) [Fintype K] (y : I → ℂ), Decomposes A K y →
    ‖bracket x y‖^2 ≤ (Fintype.card K : ℝ) * (mass x * w) * mass y

theorem transfer (M : Instrument I J O) (x y : I → ℂ)
    (A : Set (I → ℂ)) (B : ∀ j, Set (O j → ℂ))
    (hA : ∀ j, ∀ z ∈ A, M.op j z ∈ B j)
    (hy : Decomposes A K y)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (localBound : ∀ j, Estimate (B j) (M.op j x) (w j)) :
    ‖bracket x y‖^2 ≤ (Fintype.card K : ℝ) *
      (∑ j, mass (M.op j x) * w j) * mass y := by
  obtain ⟨g,hg,rfl⟩ := hy
  let z := ∑ k, g k
  have decomp (j : J) : Decomposes (B j) K (M.op j z) :=
    ⟨fun k => M.op j (g k),fun k => hA j _ (hg k), (map_sum _ _ _).symm⟩
  have b := weighted_square (fun j => bracket (M.op j x) (M.op j z))
    (fun j => (Fintype.card K : ℝ) * (mass (M.op j x) * w j))
    (fun j => mass (M.op j z))
    (fun j => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mass_nonneg _) (hw j)))
    (fun _ => mass_nonneg _) (fun j => localBound j K _ (decomp j))
  rw [← M.complete,← Finset.mul_sum,conserves] at b
  exact b

def copies (n : ℕ) (v : I → ℂ) (x : Fin n → I) : ℂ := ∏ k, v (x k)

theorem mass_copies (v : I → ℂ) (n : ℕ) :
    mass (copies n v) = mass v ^ n := by
  simp only [mass,copies,norm_prod,← Finset.prod_pow]
  have h := Fintype.prod_sum (κ := fun _ : Fin n => I)
    (fun (_ : Fin n) i => ‖v i‖ ^ 2)
  simpa using h.symm

theorem bracket_copies (x y : I → ℂ) (n : ℕ) :
    bracket (copies n x) (copies n y) = bracket x y ^ n := by
  simp only [bracket,copies,map_prod, ← Finset.prod_mul_distrib]
  have h := Fintype.prod_sum (κ := fun _ : Fin n => I)
    (fun (_ : Fin n) i => conj (x i) * y i)
  simpa using h.symm

def tensorClosed (A : Set (I → ℂ)) (n : ℕ) (A' : Set ((Fin n → I) → ℂ)) :=
  ∀ v : Fin n → I → ℂ, (∀ k, v k ∈ A) →
    (fun x : Fin n → I => ∏ i, v i (x i)) ∈ A'

omit [Fintype I] in
theorem decomposition_copies (A : Set (I → ℂ)) (n : ℕ) (A' : Set ((Fin n → I) → ℂ))
    (H : tensorClosed A n A') (y : I → ℂ) (hy : Decomposes A K y) :
    Decomposes A' (Fin n → K) (copies n y) := by
  obtain ⟨g,hg,rfl⟩ := hy
  refine ⟨fun k x => ∏ i, g (k i) (x i), fun k =>
    H (fun i => g (k i)) (fun i => hg _), ?_⟩
  funext x
  simp only [copies,Finset.sum_apply]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => K)
    (fun i k => g k (x i))).symm


/-- Data of a conversion from n copies with an output loss per branch.
    The rank bound is only imposed on the output dictionary. The input
    dictionary can contain arbitrary, possibly entangled, summands. -/
structure Conversion (A : Set (I → ℂ)) (x : I → ℂ) (n : ℕ) where
  record : Type
  [records : Fintype record]
  output : record → Type
  [outputs : ∀ j, Fintype (output j)]
  inputSet : Set ((Fin n → I) → ℂ)
  outputSet : ∀ j, Set (output j → ℂ)
  C : Instrument (Fin n → I) record output
  closed : tensorClosed A n inputSet
  preserve : ∀ j, ∀ z ∈ inputSet, C.op j z ∈ outputSet j
  loss : record → ℝ
  nonneg : ∀ j, 0 ≤ loss j
  estimate : ∀ j, Estimate (outputSet j) (C.op j (copies n x)) (loss j)

attribute [instance] Conversion.records Conversion.outputs

def moment {A : Set (I → ℂ)} {x : I → ℂ} {n : ℕ} (D : Conversion A x n) : ℝ :=
  ∑ j, mass (D.C.op j (copies n x)) * D.loss j

theorem finite_power {A : Set (I → ℂ)} {x : I → ℂ} {n : ℕ}
    (D : Conversion A x n) (y : I → ℂ) (hy : Decomposes A K y) :
    (‖bracket x y‖^2)^n ≤ (Fintype.card K : ℝ)^n * moment D * mass y ^ n := by
  have h := transfer D.C (copies n x) (copies n y) D.inputSet D.outputSet
    D.preserve (decomposition_copies A _ _ D.closed y hy) D.loss D.nonneg D.estimate
  rw [bracket_copies,mass_copies,norm_pow,← pow_mul,mul_comm n 2,pow_mul] at h
  simpa only [moment,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using h

theorem remove_constant {a b U : ℝ} (hb : 0 ≤ b)
    (h : ∀ n : ℕ, 0 < n → a ^ n ≤ U * b ^ n) : a ≤ b := by
  by_contra! big
  rcases hb.eq_or_lt with hz|hp
  · rw [← hz] at h
    have hh := h 1 (by decide)
    simp at hh
    linarith
  obtain ⟨k,_,hk⟩ := exists_nat_pow_near (le_max_right U 1)
    ((one_lt_div hp).mpr big)
  have l := h (k+1) (Nat.succ_pos _)
  rw [div_pow] at hk
  have v := (lt_div_iff₀ (by positivity : 0 < b ^ (k+1))).mp hk
  exact (not_lt.mpr (l.trans (mul_le_mul_of_nonneg_right (le_max_left U 1)
    (by positivity)))) v

/-- A record count or rounding factor U that is fixed before taking
    tensor powers drops out. No bound on the dimension is used. -/
theorem asymptotic_transfer (A : Set (I → ℂ)) (x y : I → ℂ)
    (hy : Decomposes A K y) (U θ : ℝ) (ht : 0 ≤ θ)
    (instruments : ∀ n : ℕ, 0 < n → ∃ D : Conversion A x n, moment D ≤ U * θ^n) :
    ‖bracket x y‖^2 ≤ (Fintype.card K : ℝ) * θ * mass y := by
  refine remove_constant (U := U)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ht) (mass_nonneg _)) ?_
  intro n hn
  obtain ⟨D,hd⟩ := instruments n hn
  apply (finite_power D y hy).trans
  have b := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (pow_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card K)) n))
    (pow_nonneg (mass_nonneg y) n)
  apply b.trans
  rw [mul_pow,mul_pow]
  exact le_of_eq (by ring)

def distanceSq (x y : I → ℂ) := mass (x-y)

theorem distance_eq (x y : I → ℂ) :
    distanceSq x y = mass x + mass y - 2 * (bracket x y).re := by
  simp only [distanceSq,mass,bracket,Pi.sub_apply,Complex.re_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem distance_bound (x y : I → ℂ) (hx : mass x = 1) (hs : 0 < mass y)
    (b : ℝ) (h : ‖bracket x y‖^2 ≤ b * mass y) :
    1 - distanceSq x y ≤ b := by
  rw [distance_eq,hx]
  have r : (bracket x y).re ^ 2 ≤ ‖bracket x y‖ ^ 2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith [sq_nonneg (bracket x y).im]
  apply le_of_mul_le_mul_right _ hs
  nlinarith [sq_nonneg ((bracket x y).re - mass y)]

end
end RankTransfer
