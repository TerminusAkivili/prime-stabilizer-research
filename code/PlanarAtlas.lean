import PlanarCut
open Real Finset RankTransfer
open scoped Classical
namespace Planar
noncomputable section

/-- Transport of an arbitrary four-tensor by adjoining four independent
diagonal wires and contracting their old endpoints. The length factor
is the distance between corresponding Euclidean points. This is the
same local-map rule for all four alphabets and all placements. -/
structure Atlas where
  chart : ∀ x : Corner, ℝ → FourChart x
  relay : ∀ {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D] (T : Four A B C D)
    (x u : Corner) (η a : ℝ), 0 < η → η < 1 →
    (chart u η).val T ≤ exp (a/u.wid) →
    (chart x 1).val T ≤ exp ((η*a + (dim A+dim B+dim C+dim D) *
      sqrt ((x.x-η*u.x)^2+(x.y-η*u.y)^2))/x.wid)

def atPrice (w W p : ℝ) (u : Placement) (η : ℝ) :=
  if p ≤ 0 then 0 else exp ((((W*log p+w-w*sqrt (1-2*η*(1-u.loss)+η^2))/η)-w)/u.width)

theorem atPrice_iff {W η : ℝ} (hW : 0 < W) (hη : 0 < η) (w p a : ℝ) (u : Placement) :
    atPrice w W p u η ≤ exp (a/u.width) ↔ p ≤ exp (moved w η u.loss a/W) := by
  rcases le_or_gt p 0 with hp|hp
  · rw [atPrice,if_pos hp]
    exact iff_of_true (exp_pos _).le (hp.trans (exp_pos _).le)
  rw [atPrice,if_neg hp.not_ge,exp_le_exp,div_le_div_iff_of_pos_right u.positive,
    sub_le_iff_le_add,div_le_iff₀ hη,← log_le_iff_le_exp hp,le_div_iff₀ hW,moved]
  constructor <;> intro h <;> linarith

variable {Ω Q F : Type} [Fintype F] [Fintype Q] [Nonempty F] [Nonempty Q] {m : ℕ}
    (A : Ω → Atlas) (x : Corner)

theorem wireLog_eq (F Q : Type) [Fintype F] [Fintype Q] [Nonempty F] [Nonempty Q] (m : ℕ) :
    wireLog F Q m = 2*(dim (Q × (Fin m → F))+dim (Fin m → F)) := by
  rw [wireLog,dim_prod,dim_fun,Fintype.card_fin]
  ring

theorem wireLog_pos (F Q : Type) [Fintype F] [Fintype Q] (m : ℕ) :
    0 ≤ wireLog F Q m := by
  unfold wireLog dim
  exact add_nonneg (mul_nonneg (by positivity) (log_natCast_nonneg _))
    (mul_nonneg (by positivity) (log_natCast_nonneg _))

def finalPrice (k : Ω) (T : MatrixAt Q (Data F m)) :=
  ((A k).chart x 1).val (pack T) / exp (wireLog F Q m/x.wid)

def fromAtlas [Nonempty Ω] (Q F : Type) [Fintype F] [Fintype Q]
    [Nonempty F] [Nonempty Q] (m : ℕ) :
    Plane (Cell Q (Data F m)) Ω (wire Q (Data F m)) (wireLog F Q m) x.wid where
  present := inferInstance
  positive := x.width_pos
  wire_cost := wireLog_pos _ _ _
  price := finalPrice A x
  trial k u η T := atPrice (wireLog F Q m) x.wid (finalPrice A x k T) u η
  wire_price k := by
    rw [finalPrice,packed_wire,FourChart.wires,wireLog_eq,div_self (exp_pos _).ne']
  subtract k M R := by
    unfold finalPrice
    rw [← add_div]
    exact div_le_div_of_nonneg_right (((A k).chart x 1).subtract (pack M) (pack R)) (exp_pos _).le
  move k u η T a he _ h := (atPrice_iff x.width_pos he _ _ _ _).mp h

/-- The correlation hypothesis for the product of two wires, written
multiplicatively so that the zero tensor is included. -/
def WireCorrelation (A : Ω → Atlas) : Prop :=
  ∀ (F Q : Type) [Fintype F] [Fintype Q] [Nonempty F] [Nonempty Q] (m : ℕ)
    (x : Corner) (T : MatrixAt Q (Data F m)) (r : ℝ),
    (∀ k, ((A k).chart x 1).val (pack T) ≤ r*exp (wireLog F Q m/x.wid)) →
    ‖bracket (wire Q (Data F m)) T‖^2 ≤ r*mass (wire Q (Data F m))*mass T

theorem fromAtlas_corr [Nonempty Ω] (h : WireCorrelation A) :
    Correlation (fromAtlas A x Q F m) := by
  intro T r ht
  exact h F Q m x T r (fun k => (div_le_iff₀ (exp_pos _)).mp (ht k))

theorem at_trial [Nonempty Ω] (u : Corner) {η : ℝ} (he : 0 < η) (ho : η < 1)
    (k : Ω) (T : MatrixAt Q (Data F m)) {a : ℝ}
    (h : ((A k).chart u η).val (pack T) ≤ exp ((wireLog F Q m+a)/u.wid)) :
    (fromAtlas A x Q F m).trial k (x.place u) η T ≤ exp (a/u.wid) := by
  apply (atPrice_iff x.width_pos he (wireLog F Q m) (finalPrice A x k T) a (x.place u)).mpr
  have hit := (A k).relay (pack T) x u η _ he ho h
  rw [← Corner.euclidean] at hit
  rw [finalPrice,div_le_iff₀ (exp_pos _),← exp_add]
  apply hit.trans
  rw [← add_div,Corner.place,moved]
  have eq : dim (Q × (Fin m → F))+dim (Fin m → F)+dim (Q × (Fin m → F))+dim (Fin m → F) =
      wireLog F Q m := by rw [wireLog_eq]; ring
  rw [eq]
  unfold Corner.radius
  exact le_of_eq (by congr 2; simp)

theorem trial_bill [Nonempty Ω] (u : Corner) {η : ℝ} (he : 0 < η) (ho : η < 1)
    (k : Ω) (T : MatrixAt Q (Data F m)) {c : ℝ} (hc : 0 < c)
    (h : ((A k).chart u η).val (pack T) ≤ exp (wireLog F Q m/u.wid)*c) :
    (fromAtlas A x Q F m).trial k (x.place u) η T ≤ c := by
  have eq : exp ((u.wid*log c)/u.wid) = c :=
    by rw [mul_div_cancel_left₀ _ u.width_pos.ne',exp_log hc]
  refine le_trans (at_trial A x u he ho k T (a:=u.wid*log c) ?_) eq.le
  rw [add_div,exp_add,eq]
  exact h
end
end Planar
#print axioms Planar.fromAtlas_corr
#print axioms Planar.trial_bill

