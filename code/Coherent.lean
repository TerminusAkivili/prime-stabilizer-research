/- The coherence calculation is on actual complex amplitudes, with
   arbitrary witness phases. The Fourier averages are finite sums.
   Input sum coordinate S is a spectator and can be fixed. -/
import RootMoments
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Normed.Ring.Finite
open Finset ComplexConjugate RootMoments PrimeWitness

namespace Coherent
noncomputable section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable (χ : AddChar F ℂ) (prim : χ.IsPrimitive)
include prim

theorem orthogonal (a b : F) :
    ∑ t, conj (χ (a*t)) * χ (b*t) =
    if a=b then (Fintype.card F : ℂ) else 0 := by
  simp only [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,← neg_mul,← add_mul]
  by_cases h : a=b
  · simp [h]
  · rw [if_neg h]
    have e : -a+b ≠ 0 := by
      intro he
      apply h
      linear_combination -he
    exact AddChar.sum_eq_zero_of_ne_one (prim e)

theorem fourier_energy (label : F → F) (inj : Function.Injective label)
    (v : F → ℂ) :
    ∑ t : F, ‖∑ x, χ (label x*t)*v x‖^2 =
      (Fintype.card F : ℝ)*∑ x, ‖v x‖^2 := by
  apply Complex.ofReal_injective
  have batch (x y : F) :
      ∑ t, conj (χ (label x*t)*v x) * (χ (label y*t)*v y) =
        if x=y then (Fintype.card F : ℂ) * (conj (v y) * v y) else 0 := by
    have e (t : F) : conj (χ (label x*t)*v x) * (χ (label y*t)*v y) =
        (conj (χ (label x*t))*χ (label y*t)) * (conj (v x)*v y) := by
      rw [map_mul]
      ring
    simp only [e,← sum_mul,orthogonal χ prim,inj.eq_iff]
    by_cases h : x=y <;> simp [h]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.sq_norm,Complex.ofReal_natCast,
    Complex.normSq_eq_conj_mul_self,map_sum,sum_mul_sum]
  rw [sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [sum_comm]
  simp only [batch,sum_ite_eq,mem_univ,ite_true]

/-- Unnormalized two-stage program. c b D is the sum of amplitudes over
   admissible square roots. e is the error on the final gate. -/
def branch (e : F) (c : F → F → ℂ) (v : F → ℂ) (E μ ν : F) : ℂ :=
  ∑ b, χ (b*μ) * ∑ D, χ ((D-(1-2*b)*E)*ν) *
    (if E=(1-2*b)*D+e then c b D * v D else 0)

theorem output_energy (e : F) (c : F → F → ℂ) (v : F → ℂ) (E : F) :
    (∑ ν, ∑ μ, ‖branch χ e c v E μ ν‖^2) =
      (Fintype.card F:ℝ)^2 * ∑ b, ∑ D,
        ‖if E=(1-2*b)*D+e then c b D * v D else 0‖^2 := by
  unfold branch
  have h (ν : F) := fourier_energy χ prim id Function.injective_id
      (fun b => ∑ D, χ ((D-(1-2*b)*E)*ν) *
         (if E=(1-2*b)*D+e then c b D * v D else 0))
  simp only [id_eq] at h
  simp only [h,← Finset.mul_sum]
  rw [sum_comm,pow_two,mul_assoc]
  apply congrArg ((Fintype.card F:ℝ) * ·)
  rw [Finset.mul_sum]
  refine sum_congr rfl ?_
  intro b _
  exact fourier_energy χ prim (fun D => D-(1-2*b)*E)
    (fun x y h => by dsimp at h; linear_combination h)
    (fun D => if E=(1-2*b)*D+e then c b D * v D else 0)


theorem energy (e : F) (c : F → F → ℂ) (v : F → ℂ) :
    (∑ E, ∑ ν, ∑ μ, ‖branch χ e c v E μ ν‖^2) =
      (Fintype.card F:ℝ)^2 * ∑ b, ∑ D, ‖c b D‖^2 * ‖v D‖^2 := by
  simp only [output_energy χ prim, ← Finset.mul_sum]
  apply congrArg ((Fintype.card F:ℝ)^2 * ·)
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro b _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro D _
  rw [sum_eq_single ((1-2*b)*D+e)]
  · simp [mul_pow]
  · intro E _ h
    simp [h]
  · simp

omit prim in
def coeff (d z δ ε : F) (θ : F → F → F → ℂ) (b D : F) : ℂ :=
  if b^2-b=ε then ∑ w ∈ univ.filter (fun w : F => w^2=arg d z δ b),
      θ b D w / 2 else 0

omit prim in
theorem witness_bound (d z δ ε : F) (θ : F → F → F → ℂ)
    (hθ : ∀ b D w, ‖θ b D w‖ ≤ 1) (b D : F) :
    ‖coeff d z δ ε θ b D‖^2 ≤
      (if b^2-b = ε then (weight (arg d z δ b) : ℝ) else 0)/4 := by
  by_cases h : b^2-b=ε
  · let s := univ.filter (fun w : F => w^2=arg d z δ b)
    have hh : ‖coeff d z δ ε θ b D‖ ≤ (s.card:ℝ)/2 := by
      rw [coeff,if_pos h]
      apply (norm_sum_le s _).trans
      calc
        _ ≤ ∑ _ ∈ s, (1:ℝ)/2 := by
          refine sum_le_sum (fun i _ => ?_)
          rw [norm_div]
          norm_num
          linarith [hθ b D i]
        _ = _ := by simp; ring
    rw [if_pos h]
    have e : (weight (arg d z δ b) : ℝ) = (s.card:ℝ)^2 := by
      simp [weight,roots,s]
    rw [e]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hh 2]
  · simp [coeff,h]


theorem before_shifts (d z δ ε e : F) (θ : F → F → F → ℂ)
    (hθ : ∀ b D w, ‖θ b D w‖ ≤ 1) (v : F → ℂ) :
    (∑ E, ∑ ν, ∑ μ, ‖branch χ e (coeff d z δ ε θ) v E μ ν‖^2) ≤
    (Fintype.card F:ℝ)^2 * ((count d z δ ε : ℝ)/4 * ∑ D, ‖v D‖^2) := by
  rw [energy χ prim]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hc : (count d z δ ε : ℝ) =
    ∑ b, if b^2-b=ε then (weight (arg d z δ b):ℝ) else 0 := by
    simp [count,apply_ite (Int.cast : ℤ → ℝ)]
  rw [hc, Finset.sum_div, Finset.sum_mul]
  refine sum_le_sum (fun b _ => ?_)
  rw [Finset.mul_sum]
  exact sum_le_sum (fun D _ => mul_le_mul_of_nonneg_right
    (witness_bound d z δ ε θ hθ b D) (sq_nonneg _))

/-- For each fixed S and scratch value z the left side sums output
    norm squared over both random phases and both shift pools. This
    statement still allows adversarial phases depending on the shifts. -/
theorem mean_square (odd : ringChar F ≠ 2) {d : F} (hd : ¬ IsSquare d)
    (z : F) (mark shift : Bool) (e : F → F → F)
    (θ : F → F → F → F → F → ℂ)
    (hθ : ∀ δ ε b D w, ‖θ δ ε b D w‖ ≤ 1) (v : F → ℂ) :
    (∑ δ ∈ pool F shift, ∑ ε ∈ pool F mark, ∑ E, ∑ ν, ∑ μ,
      ‖branch χ (e δ ε) (coeff d z δ ε (θ δ ε)) v E μ ν‖^2) ≤
    (pool F shift).card * ((pool F mark).card:ℝ) * (Fintype.card F:ℝ)^2 *
      (if mark then (1:ℝ)/2 else 1) * ∑ D, ‖v D‖^2 := by
  let r := (Fintype.card F:ℝ)^2 / 4 * ∑ D, ‖v D‖^2
  have hr : 0 ≤ r := mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  have raw : (∑ δ ∈ pool F shift, ∑ ε ∈ pool F mark, (count d z δ ε:ℝ)) ≤
       (if mark then (2:ℝ) else 4) * (pool F shift).card * (pool F mark).card := by
    have h := RootMoments.bound odd hd z mark shift
    cases mark <;> simp only [Bool.false_eq_true,↓reduceIte] at h ⊢ <;> exact_mod_cast h
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right raw hr) ?_)
  · rw [Finset.sum_mul]
    refine sum_le_sum (fun δ _ => ?_)
    rw [Finset.sum_mul]
    refine sum_le_sum (fun ε _ => ?_)
    apply (before_shifts χ prim d z δ ε (e δ ε) _ (hθ δ ε) v).trans
    apply le_of_eq
    dsimp [r]
    ring
  · apply le_of_eq
    dsimp [r]
    cases mark <;> norm_num <;> ring

end
end Coherent
