import BinaryPath
open Finset RankTransfer AbelPauli ComplexConjugate
open scoped Classical BigOperators
namespace Binary
noncomputable section
local notation "B" => ZMod 2
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod 2) ℂ)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z] {f g : X → ℂ}
open Planar FlatAnchor
open CubicBound (Samples poly)
variable {n k h m b : ℕ} {I L : Type} [Fintype I] [Fintype L]
local notation "P₀" => (shearPaths 2)
local notation "s₀" => (one 2)
local notation "U₀" => (simpleGate 2)

open Real
variable {u : Corner}

theorem face_cost
    (P : ThreeChart u) (f : Screen B h m → ℂ) (hf : Stab f) (z : Controls B h → ℂ) :
    P.val (face (fun q x y => z q * f (q,x,y))) ≤
      exp (ticket u B h m 0/(1+u.x)) := by
  let g : Wing B h m := fun v => f (v.1.1,zip v.1.2 v.2.1,v.2.2)
  have hg : Stab g := by
    apply hf.pull (a:=fun v : (Controls B h × Line B m) × Line B m × Data B m => (v.1.1,zip v.1.2 v.2.1,v.2.2))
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
  apply (triangle P hg).trans
  apply le_of_eq
  congr 1
  rw [Corner.charge,ticket,dim_prod]
  simp only [Data,Line,dim_fun,Fintype.card_fin,Pair,dim_prod]
  ring

theorem oriented_cost
    (P : ThreeChart u) (f : Screen B h m → ℂ) (hf : Stab f) (z : Controls B h → ℂ)
    (south : Bool) :
    P.val (orient south (face (fun q x y => z q*f (q,x,y)))) ≤
      exp (ticket u B h m 0/(1+u.x)) := by
  cases south
  · exact Binary.face_cost P f hf z
  · have eq : orient true (face (fun q x y => z q*f (q,x,y))) =
        face (fun q x y => conj (z q) * conj (f (q,x,y))) := by
      funext x
      simp [orient,reflected,face]
    rw [eq]
    exact Binary.face_cost P _ hf.starred _

theorem wing_cost (P : ThreeChart u) (θ : Slots Unit m b ≃ Fin k × Fin n)
    (c : Planar.Code B h m) (σ : Assignment Unit m b) (a : Fin m → Unit) (j : Word Unit (Planar.Label 2) m b)
    (south : Bool) (y : (Fin k → Samples 2 n) → ℂ) (hy : Decomposes (packet n k) L y) :
    P.val (wing s₀ U₀ θ c σ a j south y) ≤
      exp (ticket u B h m (log (Fintype.card L))/(1+u.x)) := by
  obtain ⟨w,hw,rfl⟩ := hy
  have eq : wing s₀ U₀ θ c σ a j south (∑ i, w i) = ∑ i, wing s₀ U₀ θ c σ a j south (w i) := by
    funext x
    cases south <;> simp [wing,orient,reflected,face,superpose,sum_apply,mul_sum,sum_mul]
    all_goals rw [sum_comm]
  have ea (i : L) : P.val (wing s₀ U₀ θ c σ a j south (w i)) ≤
      exp (ticket u B h m 0/(1+u.x)) := by
    obtain ⟨f,hf,he⟩ := path_triangle θ σ (w i) (hw i) c a j
    rw [wing,show superpose (torus 2 _) j (fun e => w i (regroup 2 θ e))
        (run (program s₀ U₀) c σ a) = (fun q x z => (P₀).corr c a q*f (q,x,z)) from
        funext (fun q => funext (fun x => funext (he q x)))]
    exact Binary.oriented_cost P f hf _ south
  rw [eq]
  apply (P.sum _ _).trans
  apply (sum_le_sum (fun i _ => ea i)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  by_cases hn : Nonempty L
  · have hx : 1+u.x≠0 := by linarith [u.hx]
    rw [show ticket u B h m (log (Fintype.card L))/(1+u.x) =
      log (Fintype.card L)+ticket u B h m 0/(1+u.x) by unfold ticket; field_simp; ring,
      exp_add,exp_log (by positivity)]
  · haveI := not_nonempty_iff.mp hn
    simp
    exact (exp_pos _).le

theorem raw_cost (P : Spectrum) {η : ℝ} (hη : 0 < η)
    (θ : Slots Unit m b ≃ Fin k × Fin n)
    (y : (Fin k → Samples 2 n) → ℂ) (hy : Decomposes (packet n k) L y)
    (j : Design.Draw B Unit Unit (Word Unit (Planar.Label 2) m b) m b h) :
    (P.chart u η).val (pack (side (program s₀ U₀) (torus 2 _) (fun e => y (regroup 2 θ e)) j)) ≤
      exp ((wireLog B (Controls B h) m+source u.x (dim (Controls B h)) (log (Fintype.card L)))/u.wid) := by
  have t := P.contract _ _ u η _ _ hη
    (Binary.wing_cost (P.top u η) θ j.1 j.2.1.1 j.2.2.1.1 j.2.2.2.1 false y hy)
    (Binary.wing_cost (P.bottom u η) θ j.1 j.2.1.2 j.2.2.1.2 j.2.2.2.2 true y hy)
  apply t.trans
  apply le_of_eq
  congr 2
  unfold ticket wireLog source
  ring
end
end Binary
#print axioms Binary.raw_cost
