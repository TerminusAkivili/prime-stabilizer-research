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

omit [AddCommGroup X] [AddCommGroup Y] in
theorem columns (h : ∀ i j,bracket (A (point i)) (A (point j))=point j i) :
    Preserves A := by
  have g : (array A)ᴴ*array A=1 := by
    ext i j
    rw [Matrix.one_apply]
    exact h i j
  simpa using (gram_iff _).mp g

theorem mode_gram (t u : 𝔽) : bracket (mode t) (mode u)=point u t :=
  ((fourier p).gram _ _).trans (first_point _ _)

omit [AddCommGroup X] in
theorem pair_preserves {V : Op (𝔽×X) (𝔽×X)} {C : 𝔽 → X → X → ℂ}
    (e : ∀ t i,V (pair (mode t) (point i))=pair (mode t) (C t i))
    (m : ∀ t i j,bracket (C t i) (C t j)=point j i) : Preserves V := by
  let F := extendOp (Z:=X) (fourier p).map.toLinearMap
  have q : Preserves (V.comp F) := by
    apply columns
    rintro ⟨t,i⟩ ⟨u,j⟩
    change bracket (V (extendOp _ _)) (V (extendOp _ _))=_
    rw [extend_point,extend_point]
    change bracket (V (pair (mode t) (point i))) (V (pair (mode u) (point j)))=_
    rw [e,e,bracket_pair,mode_gram,point_pair]
    by_cases g : t=u
    · subst u;rw [m];rfl
    simp [pair,point,g]
  let G := extendOp (Z:=X) (fourier p).symm.map.toLinearMap
  have b : Preserves G := by
    apply columns
    rintro ⟨t,i⟩ ⟨u,j⟩
    unfold G
    rw [extend_point,extend_point,bracket_pair]
    have a : Preserves (fourier p).symm.map.toLinearMap := (fourier p).symm.gram
    rw [a,first_point,first_point,point_pair];rfl
  have l : F.comp G=LinearMap.id := by
    apply basis_ext
    rintro ⟨t,i⟩
    unfold G F
    rw [LinearMap.comp_apply,extend_point,extend_pair,LinearMap.id_apply,point_pair]
    exact congrArg (fun f => pair f (point i)) ((fourier p).map.apply_symm_apply _)
  have w := b.seq q
  rwa [LinearMap.comp_assoc,l,LinearMap.comp_id] at w

end Ancilla

end
end Synthesis
#print axioms Synthesis.Ancilla.columns
#print axioms Synthesis.Ancilla.mode_gram
#print axioms Synthesis.Ancilla.pair_preserves
