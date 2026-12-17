import BinaryWave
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

theorem path_stab (c : Planar.Code B h m) (a : Fin m → Unit) :
    Stab ((P₀).factorAll (b:=b) c a) := by
  apply Stab.mul _ (Stab.const _)
  apply Stab.prod
  intro i _
  exact (price_weight (a i)).pull (Paths.affine_point c i)

theorem propagate (c : Planar.Code B h m) (a : Fin m → Unit)
    (w : Word Unit (Planar.Label 2) m b → ℂ) (hw : Stab (wave w)) :
    ∃ f : Screen B h m → ℂ, Stab f ∧
      ∀ q x z, (∑ e, w e * program s₀ U₀ c a e q x z) = (P₀).corr c a q * f (q,x,z) := by
  have k := ((path_stab (b:=b) c a).mul (hw.pull ((P₀).affine_args c a))).marginal
  refine ⟨_,k,?_⟩
  intro q x z
  simp only [(P₀).eval_path c a _ (q,x,z),wave,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro e _
  ring

theorem path_triangle
    (θ : Slots Unit m b ≃ Fin k × Fin n) (σ : Assignment Unit m b)
    (w : (Fin k → Samples 2 n) → ℂ) (hw : w ∈ packet n k)
    (c : Planar.Code B h m) (a : Fin m → Unit) (j : Word Unit (Planar.Label 2) m b) :
    ∃ f : Screen B h m → ℂ, Stab f ∧ ∀ q x z,
      superpose (torus 2 _) j (fun e => w (regroup 2 θ e))
        (run (program s₀ U₀) c σ a) q x z = (P₀).corr c a q * f (q,x,z) := by
  obtain ⟨f,hf,eq⟩ := propagate c a _ (wave_twist (σ.trans θ) (j ∘ σ) w hw)
  refine ⟨f,hf,?_⟩
  intro q x z
  rw [← eq]
  unfold superpose
  apply Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl _))
  intro e
  change _ = (torus 2 _).ch (j ∘ σ) (e ∘ σ)*w (regroup 2 (σ.trans θ) (e ∘ σ)) *
    program s₀ U₀ c a (e ∘ σ) q x z
  have he : regroup 2 (σ.trans θ) (e ∘ σ) = regroup 2 θ e := by
    funext i x
    simp [grouped]
  have phase : (torus 2 _).ch (j ∘ σ) (e ∘ σ) = (torus 2 _).ch j e :=
    Fintype.prod_equiv σ (fun i => χ (FlatAnchor.dot (e (σ i)) (j (σ i))))
      (fun i => χ (FlatAnchor.dot (e i) (j i))) (fun _ => rfl)
  rw [phase,he]
  rfl
end
end Binary
#print axioms Binary.path_stab
#print axioms Binary.propagate
#print axioms Binary.path_triangle
