import AbelPerp
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

variable {H : AddSubgroup (Label X)}

def op (v : Label X) : Module.End ℂ (X → ℂ) where
  toFun := shift v
  map_add' f g := by funext x; simp [shift,mul_add]
  map_smul' a f := shift_scale v a f

omit [Fintype X] in
theorem shift_add (v : Label X) (f g : X → ℂ) :
    shift v (f+g) = shift v f + shift v g := (op v).map_add f g

omit [Fintype X] in
theorem shift_sum {I : Type} (v : Label X) (s : Finset I) (f : I → X → ℂ) :
    shift v (∑ i ∈ s, f i) = ∑ i ∈ s, shift v (f i) := map_sum (op v) _ _

theorem add_vector {v : Label X} (hf : f ≠ 0) (J : Finset (Label X))
    (same : ∀ u ∈ J, skew u v = 1) :
    ∃ g : X → ℂ, g ≠ 0 ∧ v ∈ modes g ∧
      ∀ u ∈ J, ∀ a : ℂ, shift u f = a • f → shift u g = a • g := by
  let S : Submodule ℂ (X → ℂ) := {
    carrier := {g | ∀ u ∈ J, ∀ a : ℂ, shift u f = a • f → shift u g = a • g}
    zero_mem' := fun _ _ _ _ => by simp [show ∀ u : Label X, shift u 0 = 0 from
      fun u => (op u).map_zero]
    add_mem' := fun hg hk u hu a ha => by rw [shift_add,hg u hu a ha,hk u hu a ha,smul_add]
    smul_mem' := fun b _ hg u hu a ha => by rw [shift_scale,hg u hu a ha,smul_comm] }
  have t : ∀ g ∈ S, op v g ∈ S := by
    intro g hg u hu a ha
    change shift u (shift v g) = a • shift v g
    rw [swap,same u hu,one_smul,hg u hu a ha,shift_scale]
  have lift : f ∈ S := fun _ _ _ h => h
  letI : Nontrivial S := ⟨⟨⟨f,lift⟩,0,fun h => hf (congrArg Subtype.val h)⟩⟩
  obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue ((op v).restrict t)
  obtain ⟨g,hg⟩ := ha.exists_hasEigenvector
  have hn : (g:X → ℂ) ≠ 0 := fun e => hg.2 (Subtype.ext e)
  exact ⟨g,hn,eigen_mem hn (a:=a) (congrArg Subtype.val hg.apply_eq_smul),g.property⟩

theorem joint_vector (hi : H ≤ perp H) :
    ∃ f : X → ℂ, f ≠ 0 ∧ H ≤ modes f := by
  have get (J : Finset H) : ∃ f : X → ℂ, f ≠ 0 ∧ ∀ u ∈ J, (u:Label X) ∈ modes f := by
    induction J using Finset.induction_on with
    | empty => exact ⟨1,one_ne_zero,by simp⟩
    | @insert v J _ ih =>
      obtain ⟨f,hf,h⟩ := ih
      obtain ⟨g,hg,hv,t⟩ := add_vector (v:=(v:Label X)) hf (J.image Subtype.val) (by
        intro u hu
        obtain ⟨w,_,rfl⟩ := mem_image.mp hu
        exact hi v.property w w.property)
      refine ⟨g,hg,?_⟩
      intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · exact hv
      obtain ⟨a,ha,e⟩ := h u hu
      exact ⟨a,ha,t u (mem_image_of_mem _ hu) a e⟩
  obtain ⟨f,hf,h⟩ := get univ
  exact ⟨f,hf,fun u hu => h ⟨u,hu⟩ (mem_univ _)⟩

structure Lift (H : AddSubgroup (Label X)) where
  c : H → ℂ
  unit : ∀ u, ‖c u‖^2 = 1
  zero : c 0 = 1
  product : ∀ u v, c u*c v = v.val.2 u.val.1 * c (u+v)

omit [Fintype X] [AddCommGroup X] in
theorem scalar_unique (hf : f ≠ 0) {a b : ℂ} (e : a • f=b • f) : a=b := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
  exact mul_right_cancel₀ (show f x≠0 from hx) (congrFun e x)

theorem lift_of_vec (hf : f≠0) (t : H ≤ modes f) :
    ∃ l : Lift H, ∀ u : H, shift u f = l.c u • f := by
  have e (u : H) : ∃ c : ℂ, c ≠ 0 ∧ shift u f = c • f := t u.property
  choose c _ hc using e
  refine ⟨⟨c,fun _ => eigen_unit hf (hc _),?_,?_⟩,hc⟩
  · apply scalar_unique hf
    simpa using (hc 0).symm
  · intro u v
    have q := compose u.val v.val f
    rw [hc v,shift_scale,hc u,smul_smul,mul_comm] at q
    apply scalar_unique hf
    exact q.trans (by rw [mul_smul,← hc]; rfl)

theorem has_lift (hi : H ≤ perp H) : Nonempty (Lift H) := by
  obtain ⟨_,hn,e⟩ := joint_vector hi
  obtain ⟨l,_⟩ := lift_of_vec hn e
  exact ⟨l⟩

end
end AbelPauli
#print axioms AbelPauli.joint_vector
#print axioms AbelPauli.has_lift
