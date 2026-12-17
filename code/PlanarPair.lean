import PlanarBuild
import GaussShear
import GaussFive
import TriPrice
open Finset Real RankTransfer CubicBound Gauss ComplexConjugate
open scoped Classical
namespace Planar
noncomputable section

def close3 {A B C D E : Type} [Fintype C] (f : Tri A B C) (g : Tri D E C) : Four A B D E :=
  fun a b d e => ∑ c, f (a,b,c) * g (d,e,c)

/-- Two ordinary triangle charts from the same spectral system.
Contracting the two center legs is a local linear map at the common
origin. The capacity units of the triangles and rectangle differ. -/
structure Spectrum extends Atlas where
  top : ∀ u : Corner, ℝ → ThreeChart u
  bottom : ∀ u : Corner, ℝ → ThreeChart u
  contract : ∀ {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (f : Tri A B C) (g : Tri D E C) (u : Corner) (η r s : ℝ), 0 < η →
    (top u η).val f ≤ exp (r/(1+u.x)) → (bottom u η).val g ≤ exp (s/(1+u.x)) →
    (chart u η).val (close3 f g) ≤ exp ((r+s)/u.wid)

variable {m h b k n : ℕ} {p : ℕ} [Fact p.Prime] {u : Corner}
local notation "F" => ZMod p
abbrev Line (R : Type) (m : ℕ) := Fin m → R
abbrev Wing (R : Type) (h m : ℕ) := Tri (Controls R h × Line R m) (Line R m) (Data R m)

def face {R : Type} (f : Half (Controls R h) (Data R m)) : Wing R h m :=
  fun v => f v.1.1 (zip v.1.2 v.2.1) v.2.2

def orient {A B C : Type} (south : Bool) (f : Tri A B C) : Tri A B C :=
  if south then reflected f else f

def ticket (u : Corner) (R : Type) [Fintype R] (h m : ℕ) (r : ℝ) :=
  2*m*dim R + u.x*dim (Controls R h) + (1+u.x)*r

theorem face_cost (odd : (2:F) ≠ 0)
    (P : ThreeChart u) (f : Screen F h m → ℂ) (hf : Form p f) (z : Controls F h → ℂ) :
    P.val (face (fun q x y => z q * f (q,x,y))) ≤
      exp (ticket u F h m 0/(1+u.x)) := by
  let g : Wing F h m := fun v => f (v.1.1,zip v.1.2 v.2.1,v.2.2)
  have hg : Form p g := by
    apply hf.pull (a:=fun v : (Controls F h × Line F m) × Line F m × Data F m => (v.1.1,zip v.1.2 v.2.1,v.2.2))
    intro v w
    simp
    funext i
    simp [zip]
  have eq : face (fun q x y => z q*f (q,x,y)) =
      picked g id id id (fun x => z x.1) (fun _ => 1) (fun _ => 1) := by
    funext x
    simp [picked,g,face]
  rw [eq]
  apply (P.pull _ _ _ _ _ _ _).trans
  apply (P.stabilizer odd g hg).trans
  apply le_of_eq
  congr 1
  rw [Corner.charge,ticket,dim_prod]
  simp only [Data,Line,dim_fun,Fintype.card_fin,Pair,dim_prod]
  ring

theorem oriented_cost (odd : (2:F) ≠ 0)
    (P : ThreeChart u) (f : Screen F h m → ℂ) (hf : Form p f) (z : Controls F h → ℂ)
    (south : Bool) :
    P.val (orient south (face (fun q x y => z q*f (q,x,y)))) ≤
      exp (ticket u F h m 0/(1+u.x)) := by
  cases south
  · exact face_cost odd P f hf z
  · have eq : orient true (face (fun q x y => z q*f (q,x,y))) =
        face (fun q x y => conj (z q) * conj (f (q,x,y))) := by
      funext x
      simp [orient,reflected,face]
    rw [eq]
    exact face_cost odd P _ hf.starred _

variable {K Z H : Type} [Fintype K] [DecidableEq K]
  [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
  {s : Schedule K (Label p)} {U : Gate K (Label p) (ZMod p) Z}
  (G : Paths p K Z H s U) {L : Type} [Fintype L]

def wing (s : Schedule K (Label p)) (U : Gate K (Label p) F Z)
    (θ : Slots K m b ≃ Fin k × Fin n)
    (c : Code F h m) (σ : Assignment K m b) (a : Fin m → Z) (j : Word K (Label p) m b)
    (south : Bool) (y : (Fin k → Samples p n) → ℂ) :=
  orient south (face (superpose (torus p _) j (fun e => y (regroup p θ e))
    (run (program s U) c σ a)))

include G in
theorem wing_cost (odd : (2:F) ≠ 0) (P : ThreeChart u) (θ : Slots K m b ≃ Fin k × Fin n)
    (c : Code F h m) (σ : Assignment K m b) (a : Fin m → Z) (j : Word K (Label p) m b)
    (south : Bool) (y : (Fin k → Samples p n) → ℂ) (hy : Decomposes (block p n k) L y) :
    P.val (wing s U θ c σ a j south y) ≤
      exp (ticket u F h m (log (Fintype.card L))/(1+u.x)) := by
  obtain ⟨w,hw,rfl⟩ := hy
  have eq : wing s U θ c σ a j south (∑ i, w i) = ∑ i, wing s U θ c σ a j south (w i) := by
    funext x
    cases south <;> simp [wing,orient,reflected,face,superpose,sum_apply,mul_sum,sum_mul]
    all_goals rw [sum_comm]
  have ea (i : L) : P.val (wing s U θ c σ a j south (w i)) ≤
      exp (ticket u F h m 0/(1+u.x)) := by
    obtain ⟨f,hf,he⟩ := G.triangle odd θ σ (w i) (hw i) c a j
    rw [wing,show superpose (torus p _) j (fun e => w i (regroup p θ e))
        (run (program s U) c σ a) = (fun q x z => G.corr c a q*f (q,x,z)) from
        funext (fun q => funext (fun x => funext (he q x)))]
    exact oriented_cost odd P f hf _ south
  rw [eq]
  apply (P.sum _ _).trans
  apply (sum_le_sum (fun i _ => ea i)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  by_cases hn : Nonempty L
  · have hx : 1+u.x≠0 := by linarith [u.hx]
    rw [show ticket u F h m (log (Fintype.card L))/(1+u.x) =
      log (Fintype.card L)+ticket u F h m 0/(1+u.x) by unfold ticket; field_simp; ring,
      exp_add,exp_log (by positivity)]
  · haveI := not_nonempty_iff.mp hn
    simp
    exact (exp_pos _).le

include G in
theorem raw_cost (odd : (2:F) ≠ 0) (P : Spectrum) {η : ℝ} (hη : 0 < η)
    (θ : Slots K m b ≃ Fin k × Fin n)
    (y : (Fin k → Samples p n) → ℂ) (hy : Decomposes (block p n k) L y)
    (j : Design.Draw F K Z (Word K (Label p) m b) m b h) :
    (P.chart u η).val (pack (side (program s U) (torus p _) (fun e => y (regroup p θ e)) j)) ≤
      exp ((wireLog F (Controls F h) m+source u.x (dim (Controls F h)) (log (Fintype.card L)))/u.wid) := by
  have t := P.contract _ _ u η _ _ hη
    (wing_cost G odd (P.top u η) θ j.1 j.2.1.1 j.2.2.1.1 j.2.2.2.1 false y hy)
    (wing_cost G odd (P.bottom u η) θ j.1 j.2.1.2 j.2.2.1.2 j.2.2.2.2 true y hy)
  apply t.trans
  apply le_of_eq
  congr 2
  unfold ticket wireLog source
  ring
end
end Planar
#print axioms Planar.raw_cost
