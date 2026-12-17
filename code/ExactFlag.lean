import TensorPad
import SynthIsometry
import SynthFlags
import SpecExtension
import SynthPhysical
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

open Matrix
open Weyl (Register)

omit [Fintype Z] [AddCommGroup Y] in
theorem flag_image (e : (Y ⊕ J) ↪ Z×Y) (r : ∀ y,e (.inl y)=(0,y)) (w : Y → ℂ) :
    push e (Sum.elim w 0)=pair (point 0) w := by
  symm
  apply pushed_eq e.injective
  · rintro (y|j)
    · rw [r];simp [pair,point]
    have u : (e (.inr j)).1≠0 := by
      intro b
      have q : e (.inr j)=e (.inl (e (.inr j)).2) := by
        rw [r];exact Prod.ext b rfl
      cases e.injective q
    simp [pair,point,u]
  rintro ⟨z,y⟩ a
  have v : z≠0 := by rintro rfl;exact a ⟨.inl y,r _⟩
  simp [pair,point,v]

theorem flag_padding [DecidableEq X] {V : Matrix (Y ⊕ J) X ℂ}
    (m : Implements s) (a : Elementary p X) (b : Elementary p Y)
    (u : InRing p V) (h : Vᴴ*V=1) :
    ∃ (n : ℕ) (W : Op X ((ZMod p × Register p n) × Y)),Gate s W ∧
      ∀ (x : X → ℂ) (y : Y → ℂ),V *ᵥ x=Sum.elim y 0 → W x=pair (point 0) y := by
  obtain ⟨n,⟨v⟩⟩ := fit p (Y ⊕ J)
  let f : Y ↪ Y ⊕ J := ⟨Sum.inl,fun _ _ => Sum.inl.inj⟩
  obtain ⟨e,q⟩ := flag_injection (p:=p) f v 0
  let D := array (push e)
  have l : Dᴴ*D=1 := push_iso _ e.injective
  have t : (D*V)ᴴ*(D*V)=1 := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ Dᴴ D,l,Matrix.mul_one,h]
  have w := m a (both (both (field_site p) (reg p n)) b) ((push_ring p e).mul u) t
  refine ⟨n,_,w,fun x y r => ?_⟩
  rw [linear_mul,linear_array,LinearMap.comp_apply,linear_apply,r,flag_image _ q]

/-- The circuit can discard the entire padding flag. Its restriction to
the isometric subspace is scalar on every record, including zero records. -/
theorem restricted [DecidableEq X] {V : Matrix Y X ℂ} (m : Implements (cubes p))
    (a : Elementary p X) (b : Elementary p Y) (h : InRing p V) :
    ∃ (I : Type) (_ : Fintype I) (F : (cubes p).Θ → I → Op X Y),
      Raw (cubes p) F ∧ ∀ i,∃ z : ℂ,∀ x,(Vᴴ*V) *ᵥ x=x → F () i x=z • (V *ᵥ x) := by
  obtain ⟨J,j,Q,u,v,w⟩ := Spectral.completion h
  obtain ⟨n,W,⟨I,i,F,d,l⟩,e⟩ := flag_padding m a b u v
  refine ⟨I×(ZMod p × Register p n),inferInstance,_,(raw_cubes d).seq (.free .read),?_⟩
  rintro ⟨r,t⟩
  obtain ⟨z,k⟩ := l () r
  refine ⟨z*point 0 t,fun x q => ?_⟩
  rw [LinearMap.comp_apply,k,LinearMap.smul_apply,map_smul,e _ _ (w x q)]
  funext y
  change z*(point 0 t*(V *ᵥ x) y)=(z*point 0 t)*(V *ᵥ x) y
  rw [mul_assoc]

end
end Synthesis
#print axioms Synthesis.flag_padding
#print axioms Synthesis.restricted
