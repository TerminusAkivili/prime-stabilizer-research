import Amplification
import CodeComparison
open RankTransfer Amplification Finset Real
namespace Planar
noncomputable section
variable {I E Ω : Type} [Fintype I] [Fintype E] {wire : I → ℂ} {w W : ℝ}

/-- Finite input to the comparison at a specified tensor length. H is
    the control dimension in nats. c includes the logarithmic costs of
    the cover, the integer roundings and the simultaneous choice. -/
structure Window (w W : ℝ) where
  u : Placement
  v : Placement
  m : ℝ
  ell : ℝ
  t : ℝ
  H : ℝ
  r : ℝ
  g : ℝ
  q : ℝ
  D : ℝ
  c : ℝ
  Δ : ℝ
  η : ℝ
  size : w = 2*(2*m*ell+H)
  ht : t ≤ 1
  nt : 0 ≤ t
  floor : r*m-ell ≤ H
  upper : H ≤ r*m
  qpos : 0 ≤ q
  src : Δ+2*ell ≤ 2*m*((1-t)*r-(2*ell+r)*v.loss-(1+t)*g)
  rem : Δ+u.width*c ≤ m*(u.width*(D-q*r)-2*(2*ell+r)*u.loss)
  hη : 0 < η
  hmax : η ≤ 1/2
  small : w*η ≤ Δ/2
  large : 6*W ≤ η*Δ

/-- A finite ensemble of matrices output by the two triangles, the
    subtraction and a numerical envelope on the latter. Its estimates
    are on different systems and need not hold on the same trial. -/
structure Trials (P : Plane I Ω wire w W) (a : Window w W) (b : ℝ) where
  J : Type
  [fin : Fintype J]
  [nonempty : Nonempty J]
  M : J → I → ℂ
  R : J → I → ℂ
  C : J → ℝ
  pos : ∀ j, 0 ≤ C j
  src : ∀ j, Fits P a.v a.η (source a.t a.H b) (M j)
  uniform : ∀ j k, P.trial k a.u a.η (R j) ≤ C j
  cost : ∑ j, C j ≤ Fintype.card J*exp
    (residual a.u a.H a.q a.m a.D a.c / a.u.width)/4
  error : (∑ j, distanceSq wire (M j-R j)) ≤ Fintype.card J*mass wire/8

attribute [instance] Trials.fin Trials.nonempty

/-- External geometric and encoding input. The trial hypotheses refer
    to prices of concrete matrices and to their average squared error.
    They impose no lower bound on the cost or rank of an approximant. -/
structure Scheme (A : Set (E → ℂ)) (pivot : E) (gain : ℝ) where
  index : Type
  [indices : Fintype index]
  systems : Type
  target : index → ℂ
  nonzero : 0 < mass target
  w : ℝ
  W : ℝ
  P : Plane index systems target w W
  correlation : Correlation P
  a : Window w W
  saving : gain ≤ exp (a.m*a.g)
  encode : ∀ (L : Type) [Fintype L] (y : E → ℂ), y pivot=1 →
    distanceSq y (delta pivot) ≤ 1/100 → Decomposes A L y →
    Trials P a (log (Fintype.card L))

attribute [instance] Scheme.indices

theorem high {A : Set (E → ℂ)} {pivot : E} {gain : ℝ}
    (s : Scheme A pivot gain) : HighAccuracy A pivot gain := by
  intro L inst y hy dy ry
  have non : (0:ℝ)<Fintype.card L := by
    by_cases h : Nonempty L
    · exact_mod_cast Fintype.card_pos
    · have empty := not_nonempty_iff.mp h
      obtain ⟨f,_,rfl⟩ := ry
      simp at hy
  let a := s.a
  let z := s.encode L y hy dy ry
  have bound := approximate s.P s.correlation a.u a.v a.m a.ell a.t a.H a.r
    (log (Fintype.card L)) a.g a.q a.D a.c a.Δ a.η z.M z.R z.C a.size a.ht a.nt
    a.floor a.upper a.qpos a.src a.rem a.hη a.hmax a.small a.large s.nonzero z.pos
    z.src z.uniform z.cost z.error
  exact s.saving.trans ((exp_le_exp.mpr bound.le).trans (exp_log non).le)

/-- price is a multiplicative penalty per input block. The coordinate
    basis is the orthonormal family of phase translates of the target. -/
theorem anchor {A : Set (E → ℂ)} {e : E} {J : Type} [Fintype J] [Nonempty J]
    (T : Twirl A e J) (scale : ∀ a : ℂ, ∀ y ∈ A, a • y ∈ A)
    (price : ℝ) (hp : 0 < price) (step : ℕ) (hs : 0 < step)
    (B : (n : ℕ) → Set ((Fin n → E) → ℂ))
    (sc : ∀ n, ∀ a : ℂ, ∀ y ∈ B n, a • y ∈ B n)
    (tensor : ∀ n, tensorClosed A n (B n))
    (build : ∀ k : ℕ, 0 < k →
      Scheme (B (step*k)) (fun _ => e) (price^(step*k))) :
    Estimate A (delta e) (price⁻¹) := by
  intro K inst y ry
  have bound := fidelity T scale price hp step hs B sc tensor
    (fun k hk => high (build k hk)) y ry
  classical
  have h : bracket (delta e) y = y e := by simp [bracket,delta]
  have m : mass (delta e) = 1 := by
    rw [mass,sum_eq_single e]
    · simp [delta]
    · intro x _ hx; simp [delta,hx]
    · simp
  rw [h,m,one_mul,← div_eq_mul_inv,div_mul_eq_mul_div]
  exact (le_div_iff₀ hp).mpr bound

end
end Planar
#print axioms Planar.anchor
