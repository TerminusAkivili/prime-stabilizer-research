import AncEncode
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

omit [AddCommGroup X] in
theorem field_gram (τ : K p →+* ℂ) (x y : X → K p) {i j : X}
    (h : bracket (fun k => (x k).val) (fun k => (y k).val)=point j i) :
    bracket (fun k => τ (x k)) (fun k => τ (y k))=point j i := by
  let u (a : K p) : K p := ⟨conj a.val,K_star a.property⟩
  let b : K p := if i=j then 1 else 0
  have g : (∑ k,u (x k)*y k)=b := by
    apply (K p).subtype.injective
    rw [map_sum]
    refine h.trans ?_
    by_cases e : i=j <;> simp [b,point,e]
  have q (a : K p) : τ (u a)=conj (τ a) :=
    good_apply ((base_kron p).compatible a.property) τ rfl rfl
  have r := congrArg τ g
  rw [map_sum] at r
  simp only [map_mul,q] at r
  refine r.trans ?_
  by_cases e : i=j <;> simp [b,point,e]

def columnAt {X : Type} (σ : 𝔽 → (K p →+* ℂ)) (C : X → X → K p)
    (t : 𝔽) (i j : X) := if t=0 then point i j else σ t (C i j)

omit [AddCommGroup X] in
theorem columnAt_gram {C : X → X → K p}
    (h : ∀ i j,bracket (fun k => (C i k).val) (fun k => (C j k).val)=point j i)
    (t : 𝔽) (i j : X) :
    bracket (columnAt σ C t i) (columnAt σ C t j)=point j i := by
  unfold columnAt
  by_cases e : t=0
  · simp only [if_pos e];exact first_point i _
  simp only [if_neg e]
  exact field_gram (σ t) _ _ (h i j)

end Ancilla

end
end Synthesis
#print axioms Synthesis.Ancilla.field_gram
#print axioms Synthesis.Ancilla.columnAt_gram
