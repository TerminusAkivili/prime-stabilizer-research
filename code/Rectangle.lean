/- The rectangle comparison. Exponential prices are normalized by the
   identity wires. Correlation is a separate hypothesis used only for
   approximation. The plane itself is not constructed here. -/
import RankTransfer
open Finset Real RankTransfer ComplexConjugate
namespace Planar
noncomputable section
variable {I Ω : Type} [Fintype I]

structure Placement where
  width : ℝ
  positive : 0 < width
  loss : ℝ
  bound : 0 ≤ loss

def moved (w η d a : ℝ) :=
  η * (w+a) + w*sqrt (1-2*η*(1-d)+η^2)-w

/-- At the final rectangle the price is exp((cost-w)/W). At a trial
    placement the denominator is η times its perimeter width and the
    reference cost is η w. Zero tensors have price zero. -/
structure Plane (I Ω : Type) (wire : I → ℂ) (w W : ℝ) where
  present : Nonempty Ω
  positive : 0 < W
  wire_cost : 0 ≤ w
  price : Ω → (I → ℂ) → ℝ
  trial : Ω → Placement → ℝ → (I → ℂ) → ℝ
  wire_price : ∀ k, price k wire = 1
  subtract : ∀ k M R, price k (M-R) ≤ price k M + price k R
  move : ∀ k u η T a, 0 < η → η < 1 →
    trial k u η T ≤ exp (a/u.width) →
    price k T ≤ exp (moved w η u.loss a / W)

variable {wire : I → ℂ} {w W : ℝ}

def Correlation (P : Plane I Ω wire w W) : Prop :=
  ∀ (T : I → ℂ) (r : ℝ), (∀ k, P.price k T ≤ r) →
    ‖bracket wire T‖^2 ≤ r * mass wire * mass T

/-- A uniform bound for moving the four terminals. The surplus η²
    controls the whole second-order loss for 0 < η ≤ 1/2. -/
theorem distance (d η : ℝ) (hd : 0 ≤ d) (hη : 0 < η) (hmax : η ≤ 1/2) :
    sqrt (1-2*η*(1-d)+η^2) ≤ 1-η*(1-d)+η^2 := by
  let b := 1-η*(1-d)
  have k : 1/2 ≤ b := by unfold b; nlinarith
  have h : 1-2*η*(1-d)+η^2 ≤ (b+η^2)^2 := by
    have e : b^2 = 1-2*η*(1-d)+(η*(1-d))^2 := by dsimp [b]; ring
    linarith [sq_nonneg (η*(1-d)),sq_nonneg (η^2),
      mul_le_mul_of_nonneg_right k (sq_nonneg η),
      show (b+η^2)^2=b^2+2*b*η^2+(η^2)^2 by ring]
  exact sqrt_le_iff.mpr ⟨by change 0 ≤ b+_; nlinarith,h⟩

theorem saving {η d a Δ : ℝ} (hw : 0 ≤ w) (hd : 0 ≤ d)
    (hη : 0 < η) (hmax : η ≤ 1/2) (line : w*d+a ≤ -Δ)
    (small : w*η ≤ Δ/2) :
    moved w η d a ≤ -(η*Δ/2) := by
  rw [moved]
  linarith [mul_le_mul_of_nonneg_left (distance d η hd hη hmax) hw,
    mul_le_mul_of_nonneg_left line hη.le,mul_le_mul_of_nonneg_left small hη.le]

def Fits (P : Plane I Ω wire w W) (u : Placement)
    (η a : ℝ) (T : I → ℂ) : Prop :=
  ∀ k, P.trial k u η T ≤ exp (a/u.width)

omit [Fintype I] in
theorem quarter (P : Plane I Ω wire w W) (u : Placement)
    (η a Δ : ℝ) (T : I → ℂ) (hη : 0 < η) (hmax : η ≤ 1/2)
    (line : w*u.loss+a ≤ -Δ) (small : w*η ≤ Δ/2)
    (large : 6*W ≤ η*Δ) (fits : Fits P u η a T) (k : Ω) :
    P.price k T ≤ 1/4 := by
  have h := saving P.wire_cost u.bound hη hmax line small
  refine (P.move k u η T a hη (by linarith) (fits k)).trans ?_
  have b : moved w η u.loss a / W ≤ -3 := (div_le_iff₀ P.positive).mpr (by linarith)
  refine (exp_le_exp.mpr b).trans ?_
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 3])

/-- Passing from a Frobenius error to the correlation obstruction without
    normalizing the input or dividing by the norm of a zero tensor. -/
theorem incompatible (P : Plane I Ω wire w W) (corr : Correlation P)
    (T : I → ℂ) (nonzero : 0 < mass wire) (close : distanceSq wire T ≤ mass wire / 4)
    (bound : ∀ k, P.price k T ≤ 1/2) : False := by
  have c := corr T _ bound
  rw [distance_eq] at close
  have r : (bracket wire T).re^2 ≤ ‖bracket wire T‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith [sq_nonneg (bracket wire T).im]
  have t := r.trans c
  have y := mass_nonneg T
  have s : 0 ≤ 3*mass wire/4+mass T := by linarith
  have f := pow_le_pow_left₀ s (show 3*mass wire/4+mass T ≤ 2*(bracket wire T).re by linarith) 2
  nlinarith [sq_pos_of_pos nonzero,sq_nonneg (mass T-mass wire/4)]

omit [Fintype I] in
theorem exact_impossible (P : Plane I Ω wire w W) (M R : I → ℂ)
    (eq : M-R=wire) (m : ∀ k, P.price k M ≤ 1/4) (r : ∀ k, P.price k R ≤ 1/4) : False := by
  obtain ⟨k⟩ := P.present
  have h := P.subtract k M R
  rw [eq,P.wire_price] at h
  linarith [m k,r k]

end
end Planar
#print axioms Planar.incompatible
#print axioms Planar.exact_impossible

