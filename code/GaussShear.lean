import GaussPath
open Finset Gauss CubicBound
namespace Planar
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m b h k n : ℕ}
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {K Z H : Type} [Fintype K] [DecidableEq K]
  [AddCommGroup H] [Module (ZMod p) H] [Fintype H]

def shearPaths (p : ℕ) [Fact p.Prime] : Paths p Unit Unit (ZMod p) (one p) (simpleGate p) where
  tests _ := rfl
  correction _ _ := 1
  args _ z _ := ![z.1.1,z.1.2.2.1+z.1.2.2.2,z.2]
  affine _ := by
    intro x y
    funext _ i
    fin_cases i <;> simp
    ring
  weight _ z := ((if z.1.2.1.1+z.1.2.1.2=z.1.2.2.1+z.1.2.2.2 then (1:ℂ) else 0) *
    (p:ℂ)⁻¹) * ZMod.stdAddChar (z.1.2.2.1*z.2-z.1.2.1.1*z.2)
  quadratic _ := by
    apply Form.mul
    · apply Form.mul _ (Form.const _ _)
      apply Form.delta <;> intro x y <;> simp <;> ring
    · apply Form.phase
      intro x d
      simp
      ring
  equation a t e x z := by
    rw [simple_compute]
    simp only [basis,Fintype.prod_unique,leaf]
    by_cases h : x.1+x.2=z.1+z.2
    · simp [h,inject,mul_sum,mul_assoc]
    · simp [h]

variable {s : Schedule K (Label p)} {U : Gate K (Label p) (ZMod p) Z}
theorem Paths.triangle (P : Paths p K Z H s U) (odd : (2:F) ≠ 0)
    (θ : Slots K m b ≃ Fin k × Fin n) (σ : Assignment K m b)
    (w : (Fin k → Samples p n) → ℂ) (hw : w ∈ block p n k)
    (c : Code F h m) (a : Fin m → Z) (j : Word K (Label p) m b) :
    ∃ f : Screen F h m → ℂ, Form p f ∧ ∀ q x z,
      superpose (torus p _) j (fun e => w (regroup p θ e))
        (run (program s U) c σ a) q x z = P.corr c a q * f (q,x,z) := by
  obtain ⟨f,hf,eq⟩ := P.propagate c a _ (wave_twist odd (σ.trans θ) (j ∘ σ) w hw)
  refine ⟨f,hf,?_⟩
  intro q x z
  rw [← eq]
  unfold superpose
  apply Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl _))
  intro e
  change _ = (torus p _).ch (j ∘ σ) (e ∘ σ)*w (regroup p (σ.trans θ) (e ∘ σ)) *
    program s U c a (e ∘ σ) q x z
  have he : regroup p (σ.trans θ) (e ∘ σ) = regroup p θ e := by
    funext i x
    simp [grouped]
  have phase : (torus p _).ch (j ∘ σ) (e ∘ σ) = (torus p _).ch j e :=
    Fintype.prod_equiv σ (fun i => χ (FlatAnchor.dot (e (σ i)) (j (σ i))))
      (fun i => χ (FlatAnchor.dot (e i) (j i))) (fun _ => rfl)
  rw [phase,he]
  rfl
end
end Planar
#print axioms Planar.shearPaths
#print axioms Planar.Paths.triangle
