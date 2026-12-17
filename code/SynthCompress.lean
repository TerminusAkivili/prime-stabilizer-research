import SynthClassify
import AbelGram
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

variable {a : X → Y} {b : Y → Z}

omit [AddCommGroup X] [Fintype Y] [AddCommGroup Y] in
theorem pushed (h : Function.Injective a) (f : X → ℂ) (x : X) : push a f (a x)=f x := by
  simp [push,kernel,point,h.eq_iff,ite_mul]

omit [AddCommGroup X] [Fintype Y] [AddCommGroup Y] in
theorem pushed_off (a : X → Y) (f : X → ℂ) {y : Y} (h : y∉Set.range a) :
    push a f y=0 := by
  have e (x) : y≠a x := fun k => h ⟨_,k.symm⟩
  simp [push,kernel,point,e]

omit [AddCommGroup X] [Fintype Y] [AddCommGroup Y] in
theorem pushed_eq (h : Function.Injective a) {u : Y → ℂ}
    (v : ∀ x,u (a x)=f x) (off : ∀ y∉Set.range a,u y=0) : u=push a f := by
  funext y
  by_cases g : y∈Set.range a
  · obtain ⟨x,rfl⟩ := g;rw [pushed h,v]
  rw [off _ g,pushed_off a f g]

omit [AddCommGroup X] [AddCommGroup Y] in
theorem pushed_gram (h : Function.Injective a) (f g : X → ℂ) :
    bracket (push a f) (push a g)=bracket f g := by
  symm;unfold bracket
  apply Fintype.sum_of_injective a h
  · intro y t;rw [pushed_off a g t,mul_zero]
  · intro x;rw [pushed h,pushed h]

omit [AddCommGroup X] [AddCommGroup Y] [Fintype Y] in
theorem push_map (h : ∀ x,A (point x)=point (a x)) : A=push a :=
  basis_ext fun x => (h x).trans (push_point _ _).symm

omit [Fintype X] [Fintype Y] in
theorem decode_injection (h : Function.Injective a) :
    ∃ u : Y → Y×X,Function.Injective u ∧ ∀ x,u (a x)=(0,x) := by
  let w := Function.invFun a
  have b : Function.LeftInverse w a := Function.leftInverse_invFun h
  let u (y : Y) := (y-a (w y),w y)
  have v : Function.LeftInverse (fun t : Y×X => t.1+a t.2) u :=
    fun y => sub_add_cancel _ _
  exact ⟨u,v.injective,fun x => by simp [u,b x]⟩

theorem Gate.decode {D : Op X Z} (h : Gate s D) (e : Elementary p Y) (d : Elementary p Z)
    (k : Function.Injective b) (u : ∀ x,D (point x)=push b (A (point x))) : Gate s A := by
  obtain ⟨v,g,m⟩ := decode_injection k
  have r : (push v).comp (push b)=push (fun y : Y => ((0:Z),y)) :=
    push_map fun x => by rw [LinearMap.comp_apply,push_point,push_point,m]
  have t (f : Y → ℂ) : push v (push b f)=pair (point (0:Z)) f := by
    change ((push v).comp (push b)) f=_
    rw [r,← delta_sum f,map_sum]
    funext ⟨z,y⟩
    by_cases hz : z=0 <;> simp [sum_apply,point,pair,mul_ite,Prod.ext_iff,hz]
  exact (h.seq (Move.embed s d (both d e) g)).clear (z:=0) fun x =>
    by rw [LinearMap.comp_apply,u,t]

theorem Gate.compress {D : Op Z Z} {m : X → Z} (h : Gate s D)
    (e : Elementary p X) (d : Elementary p Y) (r : Elementary p Z)
    (j : Function.Injective m) (k : Function.Injective b)
    (u : ∀ x,D (point (m x))=push b (A (point x))) : Gate s A :=
  (Gate.seq (Move.embed s e r j) h).decode d r k fun x => by rw [LinearMap.comp_apply,push_point,u]

end
end Synthesis
#print axioms Synthesis.pushed_gram
#print axioms Synthesis.Gate.decode
#print axioms Synthesis.Gate.compress
