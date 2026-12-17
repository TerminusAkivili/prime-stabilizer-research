import SynthLarge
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

variable {T U : Op X X}

omit [AddCommGroup X] in
theorem first_point (x : X) (f : X → ℂ) : bracket (point x) f=f x := by
  simp [bracket,point,apply_ite (starRingEnd ℂ),ite_mul]

omit [AddCommGroup X] in
theorem last_point (x : X) (f : X → ℂ) : bracket f (point x)=conj (f x) := by
  rw [← bracket_symm,first_point]

omit [AddCommGroup X] [AddCommGroup Y] in
theorem adj_of_inverse (q : Preserves A) {T : Op Y X}
    (e : ∀ y,A (T y)=y) : adj A=T := by
  apply LinearMap.ext;intro y;apply bracket_ext;intro f
  rw [pairing,← q f (T y),e]

omit [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] in
theorem adj_comp (B : Op Y Z) (A : Op X Y) :
    adj (B.comp A)=(adj A).comp (adj B) := by
  apply LinearMap.ext;intro f;apply bracket_ext;intro g
  rw [pairing,LinearMap.comp_apply,LinearMap.comp_apply,pairing,pairing]

omit [AddCommGroup X] in
theorem adj_diag (f : X → ℂ) : adj (diag f)=diag (fun x => conj (f x)) := by
  apply LinearMap.ext;intro g;funext x
  change bracket (diag f (point x)) g=conj (f x)*g x
  rw [diag_point,bracket_scale_left,first_point]

theorem adj_turn (T : Clifford X Y) :
    adj T.map.toLinearMap=T.symm.map.toLinearMap :=
  adj_of_inverse T.gram fun _ => T.map.apply_symm_apply _

/-- A column operation with an executable undo circuit. -/
structure Step (s : Bench p) (T : Op X X) : Prop where
  iso : Preserves T
  mem : InRing p (array T)
  back : Gate s (adj T)

theorem Step.id (s : Bench p) (X : Type) [AddCommGroup X] [Fintype X] :
    Step s (LinearMap.id : Op X X) := by
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · rw [← linear_one,array_linear];exact identity_ring
  rw [adj_of_inverse (T:=LinearMap.id) (fun _ _ => rfl) (fun _ => rfl)]
  exact identity _ _

theorem Step.then_do (a : Step s T) (b : Step s U) : Step s (U.comp T) := by
  refine ⟨a.iso.seq b.iso,?_,by rw [adj_comp];exact b.back.seq a.back⟩
  have r : array (U.comp T)=array U*array T := by
    apply linear_injective
    rw [linear_mul,linear_array,linear_array,linear_array]
  rw [r];exact b.mem.mul a.mem

theorem Step.move (s : Bench p) (e : Elementary p X) (a : Equiv.Perm X) :
    Step s (push a) := by
  have q := pushed_gram a.injective
  refine ⟨q,?_,?_⟩
  · intro x y
    change push a (point y) x∈_
    rw [push_point,point];split <;> simp
  have b : (push a).comp (push a.symm)=LinearMap.id :=
    basis_ext fun x => by simp
  rw [adj_of_inverse q (T:=push a.symm) (LinearMap.congr_fun b)]
  exact Move.embed s e e a.symm.injective

theorem Step.scale (h : Step s T) (e : ∀ i,f i∈ringP p) (i : X) : T f i∈ringP p := by
  have a := h.mem.apply e i
  rw [← linear_apply,linear_array] at a;exact a

theorem Step.mass (h : Step s T) (f : X → ℂ) : mass (T f)=mass f := h.iso.mass _

end
end Synthesis
#print axioms Synthesis.Step.then_do
#print axioms Synthesis.Step.move
#print axioms Synthesis.adj_comp
