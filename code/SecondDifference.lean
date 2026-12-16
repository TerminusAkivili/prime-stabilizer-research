import AffinePhase
import Mathlib.Tactic.Module
open PrimeFourier Chirp Finset

namespace AffinePhase
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {V : Type} [AddCommGroup V] [Module (ZMod p) V]

/-- Polarization definition of a quadratic function, including an affine term. -/
def Quadratic (q : V → (ZMod p)) : Prop :=
  ∃ (B : V →ₗ[(ZMod p)] V →ₗ[(ZMod p)] (ZMod p)) (l : V →ₗ[(ZMod p)] (ZMod p)),
    ∀ x, q x = B x x + l x + q 0

def primeLinear (g : V → (ZMod p)) (h : ∀ x y, g (x+y) = g x + g y) : V →ₗ[(ZMod p)] (ZMod p) where
  toFun := g
  map_add' := h
  map_smul' := by
    intro t x
    have hz : g 0 = 0 := by simpa using (h 0 0).symm
    have e (n : ℕ) : g ((n:(ZMod p)) • x) = (n:(ZMod p)) * g x := by
      induction n with
      | zero => simp [hz]
      | succ n ih => simp [add_smul,h,ih,add_mul]
    simpa [ZMod.natCast_zmod_val] using e t.val

theorem midpoint (odd : (2:(ZMod p)) ≠ 0) (x y : V) :
    ((2:(ZMod p))⁻¹ • (x+y)) + ((2:(ZMod p))⁻¹ • (x-y)) = x := by
  rw [← smul_add, show x+y+(x-y) = x+x by abel,← two_smul (ZMod p),inv_smul_smul₀ odd]

theorem jensen (odd : (2:(ZMod p)) ≠ 0) (g : V → (ZMod p)) (hz : g 0 = 0)
    (h : ∀ x d, g (x+d)+g (x-d)=2*g x) : ∀ x y, g (x+y)=g x+g y := by
  intro x y
  have t := h ((2:(ZMod p))⁻¹ • (x+y)) ((2:(ZMod p))⁻¹ • (x-y))
  have e : (2:(ZMod p))⁻¹ • (x+y) - (2:(ZMod p))⁻¹ • (x-y) = y := by
    rw [← smul_sub,show x+y-(x-y) = y+y by abel,← two_smul (ZMod p),inv_smul_smul₀ odd]
  rw [midpoint odd,e] at t
  rw [t,← h _ ((2:(ZMod p))⁻¹ • (x+y)),sub_self,hz,add_zero,← two_smul (ZMod p),smul_inv_smul₀ odd]

theorem quadratic_of_second (odd : (2:(ZMod p)) ≠ 0) (q : V → (ZMod p))
    (h : ∀ x d, q (x+d)+q (x-d)-2*q x=q d+q (-d)-2*q 0) :
    Quadratic q := by
  let B (u x : V) := q (x+u) - q x - q u + q 0
  have sym (x y : V) : B x y = B y x := by dsimp [B]; rw [add_comm y]; ring
  have add (u x y : V) : B u (x+y) = B u x + B u y := by
    refine jensen odd (B u) (by simp [B]) ?_ x y
    intro v t
    dsimp [B]
    rw [show v+t+u=v+u+t by abel,show v-t+u=v+u-t by abel]
    linear_combination h (v+u) t - h v t
  let T : V →ₗ[(ZMod p)] V →ₗ[(ZMod p)] (ZMod p) := {
    toFun := fun u => primeLinear (B u) (add u)
    map_add' := by
      intro x y
      ext z
      change B (x+y) z = B x z + B y z
      rw [sym,add,sym z x,sym z y]
    map_smul' := by
      intro t x
      ext z
      change B (t • x) z = t * B x z
      rw [sym,sym x z]
      exact (primeLinear (B z) (add z)).map_smul t x }
  let l (x : V) := q x - q 0 - (2:(ZMod p))⁻¹ * T x x
  have hl (x y : V) : l (x+y) = l x + l y := by
    have s : T x y = T y x := sym _ _
    have b : T y x = q (x+y)-q x-q y+q 0 := rfl
    dsimp [l]
    simp only [map_add,LinearMap.add_apply,s,b]
    field_simp
    ring
  refine ⟨(2:(ZMod p))⁻¹ • T,primeLinear l hl,fun x => ?_⟩
  change _ = (2:(ZMod p))⁻¹ * T x x + l x + q 0
  dsimp [l]
  ring

end
end AffinePhase

