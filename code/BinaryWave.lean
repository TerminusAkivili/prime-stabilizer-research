import BinaryPhase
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

def packet (n k : ℕ) :
    Set ((Fin k → Samples 2 n) → ℂ) :=
  {f | ∃ (c : ℂ) (v : Fin k → Samples 2 n → ℂ),
    (∀ i, v i ∈ image χ poly (dict (Samples 2 n))) ∧
    f = c • (fun x : Fin k → Samples 2 n => ∏ i, v i (x i))}

theorem closed (k : ℕ) :
    tensorClosed (image χ poly (dict (Samples 2 n))) k (packet n k) := by
  intro v hv
  exact ⟨1,v,hv,(one_smul _ _).symm⟩

theorem rescaled (k : ℕ) : ∀ c : ℂ,∀ f∈packet n k,c • f∈packet n k := by
  rintro a _ ⟨c,v,hv,rfl⟩
  exact ⟨a*c,v,hv,smul_smul _ _ _⟩

variable [DecidableEq I]
theorem wave_block (θ : I ≃ Fin k × Fin n) (w : (Fin k → Samples 2 n) → ℂ)
    (hw : w ∈ packet n k) : Stab (wave (fun e => w (regroup 2 θ e))) := by
  obtain ⟨c,v,hv,rfl⟩ := hw
  have eq : wave (fun e => (c • fun x : Fin k → Samples 2 n => ∏ i, v i (x i))
      (regroup 2 θ e)) = fun X => c * ∏ i, ∑ u, v i u * atom u (readout 2 θ X i) := by
    funext X
    rw [wave,Fintype.prod_sum (κ:=fun _ => Samples 2 n),mul_sum]
    apply Fintype.sum_equiv (regroup 2 θ)
    intro e
    simp only [Pi.smul_apply,smul_eq_mul,blocks θ,prod_mul_distrib,mul_assoc]
  rw [eq]
  apply (Stab.const _).mul
  apply Stab.prod
  intro i _
  obtain ⟨u,hu,eu⟩ := hv i
  have form : Stab u := hu
  simp only [← eu,undo]
  exact (Stab.const _).mul (form.pull (a:=fun X => readout 2 θ X i)
    (by intro x y; funext a; simp [readout]))

theorem wave_twist (θ : I ≃ Fin k × Fin n) (j : I → Planar.Label 2)
    (w : (Fin k → Samples 2 n) → ℂ) (hw : w ∈ packet n k) :
    Stab (wave (fun e => (torus 2 I).ch j e*w (regroup 2 θ e))) := by
  let u := regroup 2 θ j
  let z (x : Fin k → Samples 2 n) := (∏ i, χ (dot (u i) (x i))) * w x
  have hz : z ∈ packet n k := by
    obtain ⟨c,v,hv,rfl⟩ := hw
    refine ⟨c,fun i x => χ (dot (u i) x)*v i x,?_,?_⟩
    · intro i
      obtain ⟨a,ha,ea⟩ := hv i
      exact ⟨_,translation (u i) a ha,by rw [action,ea]; rfl⟩
    · funext x
      simp only [z,Pi.smul_apply,smul_eq_mul,prod_mul_distrib]
      ring
  simp only [phases_group θ]
  exact wave_block θ z hz
end
end Binary
#print axioms Binary.wave_block
#print axioms Binary.wave_twist
