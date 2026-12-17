import SynthAccumulate
import Mathlib.LinearAlgebra.Dual.Lemmas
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

omit [Fintype I] in
theorem AddTo.total {m : I → X → Y} (h : ∀ i,AddTo s (m i)) (v : Finset I) :
    AddTo s (fun x => ∑ i∈v,m i x) := by
  induction v using Finset.induction_on with
  | empty => simpa using AddTo.const s X (0:Y)
  | @insert i v n a =>
    simp only [sum_insert n]
    exact (h i).add a

theorem AddTo.congr {a b : X → Y} (h : AddTo s a) (g : ∀ x,a x=b x) : AddTo s b :=
  funext g ▸ h

theorem AddTo.mul {a b : X → ZMod p} (h : AddTo s a) (k : AddTo s b) :
    AddTo s (fun x => a x*b x) :=
  by
    have t : AddTo s (fun y : ZMod p × ZMod p => y.1*y.2) := by
      unfold AddTo
      rw [show (fun x : Triple p => (x.1+x.2.1*x.2.2,x.2))=tof from rfl]
      exact multiply s
    have y := (h.pair k).comp t (both (field_site p) (field_site p))
    exact y.congr (fun _ => rfl)

omit [Fintype I] in
theorem AddTo.product {m : I → X → ZMod p} (h : ∀ i,AddTo s (m i)) (v : Finset I) :
    AddTo s (fun x => ∏ i∈v,m i x) := by
  induction v using Finset.induction_on with
  | empty => simpa using AddTo.const s X (1:ZMod p)
  | @insert i v n a =>
    simp only [prod_insert n]
    exact (h i).mul a

theorem test_point (s : Bench p) (e : Elementary p X) (x : X) :
    AddTo s (fun z : X => if z=x then (1:ZMod p) else 0) := by
  letI m : Module (ZMod p) X := AddCommGroup.zmodModule e
  letI pr : Module.Projective (ZMod p) X := by infer_instance
  have a (y : X) : ∃ f : X → ZMod p,AddTo s f ∧ f x=1 ∧ (y≠x → f y=0) := by
    by_cases t : y=x
    · exact ⟨_,AddTo.const s X 1,rfl,fun h => (h t).elim⟩
    obtain ⟨d,b⟩ : ∃ d : X →+ ZMod p,d (y-x)=1 := by
      obtain ⟨d,b⟩ := @Module.Projective.exists_dual_eq_one X inferInstance (ZMod p) inferInstance m pr (y-x)
        (sub_ne_zero.mpr t)
      exact ⟨d.toAddMonoidHom,b⟩
    rw [map_sub] at b
    refine ⟨_,(AddTo.const s X (1+d x)).add (AddTo.hom s d).neg,?_,?_⟩
    · exact add_neg_cancel_right _ _
    intro _
    change 1+d x + -d y=0
    rw [← sub_eq_add_neg,sub_eq_zero,← b,sub_add_cancel]
  choose m g u v using a
  have q : (fun z => ∏ i∈univ.erase x,m i z) = fun z => if z=x then (1:ZMod p) else 0 := by
    funext z
    split
    · subst z;exact prod_eq_one fun i _ => u i
    · rename_i h
      exact prod_eq_zero (mem_erase.mpr ⟨h,mem_univ z⟩) (v z h)
  rw [← q]
  exact AddTo.product g _

theorem table (s : Bench p) (e : Elementary p X) (d : Elementary p Y) (a : X → Y) :
    AddTo s a := by
  letI : Module (ZMod p) Y := AddCommGroup.zmodModule d
  let f (x : X) : ZMod p →+ Y := {
    toFun r := r • a x
    map_zero' := zero_smul _ _
    map_add' r v := add_smul _ _ _ }
  have t (x : X) := (test_point s e x).comp (AddTo.hom s (f x)) (field_site p)
  simpa [f,ite_smul] using AddTo.total t univ

theorem Move.embed (s : Bench p) (e : Elementary p X) (d : Elementary p Y)
    {a : X → Y} (h : Function.Injective a) : Move s a := by
  obtain ⟨b,g⟩ := h.hasLeftInverse
  have q := (((table s e d a).eval d).seq (Move.swap s Y X)).seq (table s d e b).neg
  exact (q.seq (Move.swap s X Y)).clear fun x => Prod.ext rfl (by simp [g x])

end
end Synthesis
#print axioms Synthesis.test_point
#print axioms Synthesis.table
#print axioms Synthesis.Move.embed
