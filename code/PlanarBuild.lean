import PlanarAtlas
open Finset Real RankTransfer Amplification
open scoped BigOperators
namespace Planar
noncomputable section

/-- A finite menu of scalar inequalities. Only the last two conditions
depend on m. -/
structure Criteria (x u v : Corner) (ell r g q ρ l d A B c E : ℝ) : Prop where
  positive : 0 < ρ
  below : ρ < 1
  cover : CoverTest l c d
  error : ErrorTest ρ A l E
  spare : r < E
  tests : 0 ≤ B
  strict : Strict (x.place u) (x.place v) ell v.x r g q (decay ρ d)

variable {x u v : Corner} {ell r g q ρ l d A B c D : ℝ} {m b : ℕ}

namespace Criteria
def Ready (_c0 : Criteria x u v ell r g q ρ l d A B c D) (k t m : ℕ) : Prop :=
  0 < m ∧ WithRisk m k t B r D ∧
    Nonempty (Scale (x.place u) (x.place v) ell v.x r g q (decay ρ d) x.wid m)

theorem eventual (c0 : Criteria x u v ell r g q ρ l d A B c D) (k t : ℕ) :
    ∀ᶠ m : ℕ in Filter.atTop, c0.Ready k t m := by
  filter_upwards [Filter.eventually_gt_atTop 0,small_risk k t c0.tests c0.spare,
    c0.strict.scales x.wid] with n hn h s using ⟨hn,h,s⟩

end Criteria

variable {F I R Z K Y J Ω : Type} [Field F] [Fintype F]
    [Fintype R] [Nonempty R] [Fintype Z] [Nonempty Z] [Fintype J] [Nonempty J]
    [Fintype K] [DecidableEq K] [Fintype Y] [DecidableEq Y] [Zero Y]
    [Nonempty (Slots K m b)] [Nonempty Ω] {perm : F → Equiv.Perm (Pair F)}
    {s : Schedule K Y} {U : Gate K Y F Z}

abbrev Ctl (F : Type) [Fintype F] (r : ℝ) (m : ℕ) := Controls F (control (dim F) r m)

theorem control_dim (F : Type) [Fintype F] (r : ℝ) (m : ℕ) :
    dim (Ctl F r m) = weight (dim F) r m := by
  rw [dim_fun,Fintype.card_fin,weight]

theorem control_card (F : Type) [Field F] [Fintype F] {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    (Fintype.card (Ctl F r m):ℝ) ≤ exp (r*m) := by
  have hp : 0 < dim F := log_pos (by exact_mod_cast Fintype.one_lt_card)
  rw [← log_le_iff_le_exp (by positivity)]
  exact (control_dim F r m).trans_le (control_bounds hp hr m).2

def resize {w w' W : ℝ} (e : w'=w) (a : Window w W) : Window w' W where
  u := a.u
  v := a.v
  m := a.m
  ell := a.ell
  t := a.t
  H := a.H
  r := a.r
  g := a.g
  q := a.q
  D := a.D
  c := a.c
  Δ := a.Δ
  η := a.η
  size := e.trans a.size
  ht := a.ht
  nt := a.nt
  floor := a.floor
  upper := a.upper
  qpos := a.qpos
  src := a.src
  rem := a.rem
  hη := a.hη
  hmax := a.hmax
  small := e.symm ▸ a.small
  large := a.large

variable (test : Criteria x u v (dim F) r g q ρ l d A B c D)
    (design : Design F I R (control (dim F) r m) m perm)
    (atlas : Ω → Atlas)

def comparison (test : Criteria x u v (dim F) r g q ρ l d A B c D)
    (stage : test.Ready (Fintype.card K) (Fintype.card Y) m) :
    Window (wireLog F (Ctl F r m) m) x.wid :=
  resize (show wireLog F (Ctl F r m) m = baseline (dim F) r m by
    rw [wireLog,control_dim,baseline]; ring) (stage.2.2.some.window test.strict)

namespace Design
variable {h : ℕ}

omit [Nonempty (Slots K m b)] [Nonempty R] [Nonempty Ω] [DecidableEq Y] [Fintype Y] [Zero Y] in
theorem all_bills (Z J : Type) [Fintype Z] [Nonempty Z] [Fintype J] [Nonempty J]
    (D : Design F I R h m perm) (law : D.Law ρ) (hp : 0 < ρ) (hp' : ρ < 1)
    (cap : D.Capacity u q) :
    (∑ j : Draw F K Z J m b h, D.bill u d j.1) ≤
      Fintype.card (Draw F K Z J m b h)*exp (q*dim (Controls F h)-m*decay ρ d+overhead m)/4 := by
  rw [mul_div_assoc,← avg_le_iff,avg_pair]
  simp only [Fintype.expect_const]
  exact D.average_bill law hp hp' cap d

end Design

set_option maxHeartbeats 1200000 in
def trials
    (stage : test.Ready (Fintype.card K) (Fintype.card Y) m)
    (hb : (b:ℝ) = m*B) (vU : Valid s U perm) (hs : s.Balanced B A)
    (law : design.Law ρ) (cap : design.Capacity u q)
    (cost : ∀ k, design.allowed u ((atlas k).chart u (comparison test stage).η) c)
    (T : Phases (Word K Y m b) J 0) (y : Word K Y m b → ℂ)
    (hy : y 0 = 1) (dy : distanceSq y (delta 0) ≤ 1/100)
    (a : ℝ) (raw : ∀ (j : Design.Draw F K Z J m b (control (dim F) r m)) k,
      ((atlas k).chart v (comparison test stage).η).val
        (pack (side (program s U) T y j)) ≤
        exp ((wireLog F (Ctl F r m) m+source v.x (weight (dim F) r m) a)/v.wid)) :
    Trials (fromAtlas atlas x (Ctl F r m) F m) (comparison test stage) a where
  J := Design.Draw F K Z J m b (control (dim F) r m)
  M := side (program s U) T y
  R := remove s (program s U) T y l design.marks
  C j := design.bill u d j.1
  pos _ := design.bill_nonneg _ _ _
  src j k := at_trial atlas x v (comparison test stage).hη
    (by linarith [(comparison test stage).hmax]) _ _ (raw j k)
  uniform j k := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro z hz
    apply trial_bill atlas x u (comparison test stage).hη
      (by linarith [(comparison test stage).hmax]) _ _ ((design.bill_nonneg _ _ _).trans_lt hz)
    exact (design.residual_bound vU T y j _ (cost k) test.cover).trans
      (mul_le_mul_of_nonneg_left hz.le (exp_pos _).le)
  cost := by
    apply (design.all_bills (K:=K) (b:=b) (d:=d) Z J law test.positive test.below cap).trans
    change _ ≤ _*exp (residual (x.place u) (weight (dim F) r m) q m (decay ρ d) (overhead m)/
      (x.place u).width)/4
    rw [residual,mul_div_cancel_left₀ _ (x.place u).positive.ne',← control_dim]
  error := error_records vU.action
    ⟨stage.1,hb,hs,test.positive,test.below,test.error,design.measured law⟩ stage.2.1
      (control_card F test.strict.hr m) T y hy dy

end
end Planar
#print axioms Planar.trials

