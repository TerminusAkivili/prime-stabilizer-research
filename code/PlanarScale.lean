import PlanarAnchor

/- Strict per-site inequalities give a finite comparison at every
sufficiently large length. All constants, the floor, and the common
scale of the two changes of placement are kept in the statement. -/
open Real Finset Filter
namespace Planar
noncomputable section

theorem eventual_linear {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∀ᶠ m : ℕ in atTop, c ≤ (m:ℝ)*a := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (c/a))]
    with m hm using (div_le_iff₀ ha).mp hm

theorem eventual_log {a : ℝ} (ha : 0 < a) (b c : ℝ) (hb : 0 ≤ b) :
    ∀ᶠ m : ℕ in atTop, c+b*log ((m:ℝ)+1) ≤ m*a := by
  let t := a/(2*(b+1))
  have ht : 0 < t := by unfold t; positivity
  have hbt : b*t ≤ a/2 := by
    have e : (b+1)*t = a/2 := by
      unfold t
      field_simp
    linarith
  have lim : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun m : ℕ => (m:ℝ)) (fun m => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (isLittleO_log_id_atTop.bound ht),
    eventual_linear (show 0 < a/2 by positivity) (c+b*t)] with m hm hn
  change ‖log ((m:ℝ)+1)‖ ≤ t*‖(m:ℝ)+1‖ at hm
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (m:ℝ)+1)] at hm
  have h := (le_abs_self _).trans hm
  linarith [mul_le_mul_of_nonneg_left h hb, mul_le_mul_of_nonneg_left hbt (Nat.cast_nonneg (α:=ℝ) m)]

theorem absorb_polynomial {a : ℝ} (ha : 0 < a) (b : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, c*((m:ℝ)+1)^b ≤ exp (m*a) := by
  filter_upwards [eventual_log ha b (log c) (Nat.cast_nonneg _)] with m hm
  rw [← log_le_iff_le_exp (by positivity),log_mul hc.ne' (by positivity),log_pow]
  exact hm

def control (ell r : ℝ) (m : ℕ) := ⌊r*(m:ℝ)/ell⌋₊
def weight (ell r : ℝ) (m : ℕ) := (control ell r m:ℝ)*ell
def baseline (ell r : ℝ) (m : ℕ) := 2*(2*(m:ℝ)*ell+weight ell r m)
def overhead (m : ℕ) := log (4*((m:ℝ)+1))

theorem control_bounds {ell r : ℝ} (he : 0 < ell) (hr : 0 ≤ r) (m : ℕ) :
    r*(m:ℝ)-ell ≤ weight ell r m ∧ weight ell r m ≤ r*m := by
  have hi := Nat.lt_floor_add_one (r*(m:ℝ)/ell)
  have lo := Nat.floor_le (show 0 ≤ r*(m:ℝ)/ell by positivity)
  change r*(m:ℝ)/ell < (control ell r m:ℝ)+1 at hi
  unfold weight
  exact ⟨by linarith [(div_lt_iff₀ he).mp hi],(le_div_iff₀ he).mp lo⟩

def marginA (v : Placement) (ell t r g : ℝ) :=
  2*((1-t)*r-(2*ell+r)*v.loss-(1+t)*g)
def marginB (u : Placement) (ell r q D : ℝ) :=
  u.width*(D-q*r)-2*(2*ell+r)*u.loss

/-- These are the two strict placement tests, independent of m. -/
structure Strict (u v : Placement) (ell t r g q D : ℝ) : Prop where
  he : 0 < ell
  hr : 0 ≤ r
  ht : t ≤ 1
  nt : 0 ≤ t
  hq : 0 ≤ q
  src : 0 < marginA v ell t r g
  rem : 0 < marginB u ell r q D

variable {u v : Placement} {ell t r g q D W : ℝ}

structure Scale (u v : Placement) (ell t r g q D W : ℝ) (m : ℕ) where
  δ : ℝ
  η : ℝ
  src : δ+2*ell ≤ m*marginA v ell t r g
  rem : δ+u.width*overhead m ≤ m*marginB u ell r q D
  hη : 0 < η
  hmax : η ≤ 1/2
  small : baseline ell r m*η ≤ δ/2
  large : 6*W ≤ η*δ

def Scale.window {m : ℕ} (h : Strict u v ell t r g q D)
    (s : Scale u v ell t r g q D W m) : Window (baseline ell r m) W where
  u := u
  v := v
  m := m
  ell := ell
  t := t
  H := weight ell r m
  r := r
  g := g
  q := q
  D := D
  c := overhead m
  Δ := s.δ
  η := s.η
  size := rfl
  ht := h.ht
  nt := h.nt
  floor := (control_bounds h.he h.hr m).1
  upper := (control_bounds h.he h.hr m).2
  qpos := h.hq
  src := by
    have hs := s.src
    unfold marginA at hs
    linarith
  rem := s.rem
  hη := s.hη
  hmax := s.hmax
  small := s.small
  large := s.large

theorem Strict.scales (h : Strict u v ell t r g q D) (W : ℝ) :
    ∀ᶠ m : ℕ in atTop, Nonempty (Scale u v ell t r g q D W m) := by
  let a := marginA v ell t r g
  let b := marginB u ell r q D
  let d := min a b/2
  let l := 2*(2*ell+r)
  let η := min (1/2) (d/(2*l))
  have ha : 0 < a := h.src
  have hb : 0 < b := h.rem
  have hd : 0 < d := by unfold d; positivity
  have he := h.he
  have hr := h.hr
  have hl : 0 < l := by unfold l; positivity
  have hi : 0 < η := by unfold η; positivity
  have H₁ : 0 < a-d := by unfold d; linarith [min_le_left a b]
  have H₂ : 0 < b-d := by unfold d; linarith [min_le_right a b]
  have hη : η ≤ d/(2*l) := min_le_right _ _
  have stay : l*η ≤ d/2 := by linarith [(le_div_iff₀ (by positivity : 0 < 2*l)).mp hη]
  filter_upwards [eventual_linear H₁ (2*ell), eventual_log H₂ u.width
    (u.width*log 4) u.positive.le, eventual_linear (mul_pos hi hd) (6*W)] with m m₁ m₂ m₃
  have base : baseline ell r m ≤ m*l := by
    unfold baseline l
    linarith [(control_bounds he hr m).2]
  refine ⟨⟨m*d,η,?_,?_,hi,min_le_left _ _,?_,?_⟩⟩
  · change _ ≤ m*a
    linarith
  · change _ ≤ m*b
    rw [overhead,log_mul (by norm_num) (by positivity)]
    linarith
  · linarith [mul_le_mul_of_nonneg_right base hi.le,
      mul_le_mul_of_nonneg_left stay (Nat.cast_nonneg (α:=ℝ) m)]
  · linarith

theorem overhead_exact (m : ℕ) : exp (overhead m)/4 = (m:ℝ)+1 := by
  rw [overhead,exp_log (by positivity)]
  ring

end
end Planar
#print axioms Planar.Strict.scales

