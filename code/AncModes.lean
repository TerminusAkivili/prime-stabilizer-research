import AncOrthogonal
import AncConjugates
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
    [AddCommGroup Z] [Fintype Z] {f g : X → ℂ} {A : Op X Y} {B : Op Y Z}
    {u : Label X}
open Postselect (Triple cubic)
open RegisterPath (normal normal_sq normal_ne)
open Planar (cubicUnit unit_cubic)
variable {s : Bench p} {I J : Type} [Fintype I] [Fintype J]
    {F : s.Θ → I → Op X Y} {G : s.Θ → J → Op Y Z}
namespace Ancilla
local notation "𝔽" => ZMod p
local notation "χ" => ZMod.stdAddChar
open Matrix
variable {σ : ZMod p → (K p →+* ℂ)}

def mode (t : 𝔽) := (fourier p).map.toLinearMap (point t)

def dc (p : ℕ) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun _ _ => (p:ℂ)⁻¹

def translate (a : 𝔽) : Matrix 𝔽 𝔽 ℂ :=
  Matrix.of fun i j => if j=i+a then 1 else 0

theorem mode_apply (t i : 𝔽) : mode t i=normal 𝔽*χ (i*t) := fourier_point t i

theorem dc_mode (t : 𝔽) : dc p *ᵥ mode t=if t=0 then mode t else 0 := by
  funext i
  change (∑ j : 𝔽,(p:ℂ)⁻¹*mode t j)=_
  by_cases u : t=0
  · subst t
    have q : (p:ℂ)≠0 := by exact_mod_cast (Fact.out:p.Prime).ne_zero
    simp [mode_apply,ZMod.card,q]
  have e : ∑ j : 𝔽,χ (j*t)=0 := by
    simpa [u,mul_comm t] using row_sum (-t)
  simp only [if_neg u,Pi.zero_apply,mode_apply,← mul_sum,e,mul_zero]

theorem shift_mode (a t : 𝔽) : translate a *ᵥ mode t=χ (a*t) • mode t := by
  funext i
  change (∑ j,(if j=i+a then (1:ℂ) else 0)*mode t j)=_
  simp [ite_mul,mode_apply,add_mul,AddChar.map_add_eq_mul]
  ring

def Encoded (σ : 𝔽 → (K p →+* ℂ)) (x : K p) : Prop :=
  ∃ C : Matrix 𝔽 𝔽 ℂ,(∀ i j,C i j∈localRing p) ∧
    ∀ t,C *ᵥ mode t=if t=0 then 0 else σ t x • mode t

theorem encode_shift (a : 𝔽) (x : K p)
    (h : ∀ t : 𝔽,t≠0 → σ t x=χ (a*t)) : Encoded (p:=p) σ x := by
  unfold Encoded
  refine ⟨translate (p:=p) a-dc p,?_,?_⟩
  · intro i j
    rw [Matrix.sub_apply,translate,Matrix.of_apply,dc,Matrix.of_apply]
    apply (localRing p).sub_mem _ (local_inv p)
    split <;> simp
  intro t
  rw [sub_mulVec,shift_mode,dc_mode]
  by_cases e : t=0
  · subst t;simp
  rw [if_neg e,if_neg e,sub_zero,h t e]

end Ancilla

end
end Synthesis
#print axioms Synthesis.Ancilla.dc_mode
#print axioms Synthesis.Ancilla.shift_mode
#print axioms Synthesis.Ancilla.encode_shift
