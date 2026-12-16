import Rectangle
open Finset Real RankTransfer ComplexConjugate
namespace Planar
noncomputable section
variable {I Ω : Type} [Fintype I]

variable {wire : I → ℂ} {w W : ℝ}
def source (v H b : ℝ) := 2*((1+v)*b-(1-v)*H)
def residual (u : Placement) (H q m D c : ℝ) := u.width*(q*H-m*D+c)

theorem source_line (v : Placement) (m ell t H r b g Δ : ℝ)
    (ht : t ≤ 1) (nt : 0 ≤ t) (floor : r*m-ell ≤ H)
    (upper : H ≤ r*m) (budget : b ≤ m*g)
    (margin : Δ+2*ell ≤ 2*m*((1-t)*r-(2*ell+r)*v.loss-(1+t)*g)) :
    2*(2*m*ell+H)*v.loss + source t H b ≤ -Δ := by
  unfold source
  linarith [mul_le_mul_of_nonneg_right upper v.bound,
    mul_le_mul_of_nonneg_left floor (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_left budget (by linarith : 0 ≤ 1+t),mul_nonneg nt (show 0 ≤ ell by linarith)]

theorem residual_line (u : Placement) (m ell H r q D c Δ : ℝ)
    (upper : H ≤ r*m) (qpos : 0 ≤ q)
    (margin : Δ+u.width*c ≤ m*(u.width*(D-q*r)-2*(2*ell+r)*u.loss)) :
    2*(2*m*ell+H)*u.loss + residual u H q m D c ≤ -Δ := by
  unfold residual
  linarith [mul_le_mul_of_nonneg_right upper u.bound,
    mul_le_mul_of_nonneg_left upper (mul_nonneg u.positive.le qpos)]

variable {J : Type} [Fintype J] [Nonempty J]

/-- Simultaneous choice from a finite ensemble. C is a majorant on
    trial prices, valid uniformly over the plane. It is unnecessary
    to choose an optimal trial separately for each spectral system. -/
theorem good_record (P : Plane I Ω wire w W)
    (u : Placement) (η b : ℝ) (M R : J → I → ℂ) (C : J → ℝ)
    (nz : 0 < mass wire) (pos : ∀ j, 0 ≤ C j)
    (uniform : ∀ j k, P.trial k u η (R j) ≤ C j)
    (cost : ∑ j, C j ≤ Fintype.card J * exp (b/u.width)/4)
    (error : (∑ j, distanceSq wire (M j-R j)) ≤ Fintype.card J*mass wire/8) :
    ∃ j, distanceSq wire (M j-R j) ≤ mass wire/4 ∧ Fits P u η b (R j) := by
  let a := exp (b/u.width)
  have ha : 0 < a := exp_pos _
  by_contra! h
  have step (j : J) :
      mass wire*a < 4*distanceSq wire (M j-R j)*a + C j*mass wire := by
    by_cases ok : distanceSq wire (M j-R j) ≤ mass wire/4
    · have big : a < C j := lt_of_not_ge (fun small => h j ok (fun k => (uniform j k).trans small))
      have dn : 0 ≤ distanceSq wire (M j-R j) := mass_nonneg _
      nlinarith
    · nlinarith [pos j]
  have e := sum_lt_sum_of_nonempty univ_nonempty (fun j _ => step j)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← sum_mul,← sum_mul,
    ← mul_sum] at e
  have n : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  change (∑ j, C j) ≤ Fintype.card J*a/4 at cost
  linarith [mul_le_mul_of_nonneg_right cost nz.le,
    mul_le_mul_of_nonneg_right error ha.le,show 0 < (Fintype.card J:ℝ)*mass wire*a by positivity]

/-- A finite-size necessary inequality for a low-cost trial. It gives
    a strict lower bound for the log rank b of a source whenever all
    its associated matrices have the stated costs and mean square. -/
theorem approximate (P : Plane I Ω wire w W) (corr : Correlation P)
    (u v : Placement) (m ell t H r b g q D c Δ η : ℝ)
    (M R : J → I → ℂ) (C : J → ℝ)
    (nw : w = 2*(2*m*ell+H))
    (ht : t ≤ 1) (nt : 0 ≤ t) (floor : r*m-ell ≤ H) (upper : H ≤ r*m)
    (qpos : 0 ≤ q)
    (src : Δ+2*ell ≤ 2*m*((1-t)*r-(2*ell+r)*v.loss-(1+t)*g))
    (rem : Δ+u.width*c ≤ m*(u.width*(D-q*r)-2*(2*ell+r)*u.loss))
    (hη : 0 < η) (hmax : η ≤ 1/2)
    (small : w*η ≤ Δ/2) (large : 6*W ≤ η*Δ)
    (nz : 0 < mass wire) (pos : ∀ j, 0 ≤ C j)
    (sourceCost : ∀ j, Fits P v η (source t H b) (M j))
    (uniform : ∀ j k, P.trial k u η (R j) ≤ C j)
    (cost : ∑ j, C j ≤ Fintype.card J*exp (residual u H q m D c/u.width)/4)
    (error : (∑ j, distanceSq wire (M j-R j)) ≤ Fintype.card J*mass wire/8) :
    m*g < b := by
  by_contra! low
  obtain ⟨j,hj,rj⟩ := good_record P _ _ _ M R C nz pos uniform cost error
  have src' := source_line v m ell t H r b g Δ ht nt floor upper low src
  have rem' := residual_line u m ell H r q D c Δ upper qpos rem
  rw [← nw] at src' rem'
  apply incompatible P corr _ nz hj
  intro k
  linarith [P.subtract k (M j) (R j),quarter P v _ _ _ _ hη hmax src' small large (sourceCost j) k,
    quarter P u _ _ _ _ hη hmax rem' small large rj k]

omit [Fintype I] in
theorem exact (P : Plane I Ω wire w W)
    (u v : Placement) (m ell t H r b g q D c Δ η : ℝ) (M R : I → ℂ)
    (nw : w = 2*(2*m*ell+H))
    (ht : t ≤ 1) (nt : 0 ≤ t) (floor : r*m-ell ≤ H) (upper : H ≤ r*m)
    (qpos : 0 ≤ q)
    (src : Δ+2*ell ≤ 2*m*((1-t)*r-(2*ell+r)*v.loss-(1+t)*g))
    (rem : Δ+u.width*c ≤ m*(u.width*(D-q*r)-2*(2*ell+r)*u.loss))
    (hη : 0 < η) (hmax : η ≤ 1/2)
    (small : w*η ≤ Δ/2) (large : 6*W ≤ η*Δ)
    (sourceCost : Fits P v η (source t H b) M)
    (resCost : Fits P u η (residual u H q m D c) R)
    (identity : M-R = wire) : m*g < b := by
  by_contra! low
  have src' := source_line v m ell t H r b g Δ ht nt floor upper low src
  have rem' := residual_line u m ell H r q D c Δ upper qpos rem
  rw [← nw] at src' rem'
  exact exact_impossible P M R identity
    (quarter P v _ _ _ _ hη hmax src' small large sourceCost)
    (quarter P u _ _ _ _ hη hmax rem' small large resCost)

end
end Planar
#print axioms Planar.approximate
#print axioms Planar.exact

