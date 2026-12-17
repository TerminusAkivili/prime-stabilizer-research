import AncSign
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

/-- A reflection with coefficient two divided by the squared axis length. -/
def mirror {X : Type} [Fintype X] (a : ℂ) (v : X → ℂ) : Op X X where
  toFun f := f-(a*bracket v f) • v
  map_add' f g := by
    have e : bracket v (f+g)=bracket v f+bracket v g := by
      simp [bracket,mul_add,sum_add_distrib]
    rw [e,mul_add,add_smul];abel
  map_smul' z f := by
    rw [bracket_scale,mul_left_comm a,smul_sub,smul_smul];rfl

omit [AddCommGroup X] in
theorem mirror_apply (a : ℂ) (v f : X → ℂ) : mirror a v f=f-(a*bracket v f) • v := rfl

omit [AddCommGroup X] in
theorem mirror_scale (a z : ℂ) (v : X → ℂ) :
    mirror a (z • v)=mirror (a*(conj z*z)) v := by
  apply LinearMap.ext;intro f
  rw [mirror_apply,mirror_apply,bracket_scale_left,smul_smul]
  congr 2;ring

theorem pull_mirror (u : Gate s A) {D : Op Y X} (v : Gate s D)
    (b : Preserves A) (q : ∀ x,D (A x)=x) (h : Gate s (mirror z (A f))) :
    Gate s (mirror z f) := by
  apply ((u.seq h).seq v).on_points
  intro x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,mirror_apply,mirror_apply,b,map_sub,map_smul,q,q]

theorem embedded {a : X → Y} (b : Function.Injective a) (e : Elementary p X) (d : Elementary p Y)
    (h : Gate s (mirror z (push a f))) : Gate s (mirror z f) := by
  apply h.compress e e d b b
  intro x
  rw [← push_point,mirror_apply,mirror_apply,pushed_gram b,map_sub,map_smul]

theorem mirror_swap (s : Bench p) (e : Elementary p X) (i j : X) :
    Gate s (mirror 1 (point i-point j)) := by
  have h := Move.embed s e e (Equiv.swap i j).injective
  apply Gate.on_points h
  intro x
  rw [push_point,mirror_apply,one_mul]
  have r : bracket (point i-point j) (point x)=point x i-point x j := by
    have t (v u w : X → ℂ) : bracket (v-u) w=bracket v w-bracket u w := by
      simp [bracket,sub_mul,sum_sub_distrib]
    rw [t,first_point,first_point]
  rw [r]
  by_cases k : i=j
  · subst i;simp
  by_cases b : x=i
  · subst x;rw [Equiv.swap_apply_left,show point i i=1 from if_pos rfl,
      show point i j=0 from if_neg (Ne.symm k),sub_zero,one_smul];abel
  by_cases c : x=j
  · subst x;rw [Equiv.swap_apply_right,show point j i=0 from if_neg k,
      show point j j=1 from if_pos rfl,zero_sub,neg_smul,one_smul];abel
  rw [Equiv.swap_apply_of_ne_of_ne b c,show point x i=0 from if_neg (Ne.symm b),
    show point x j=0 from if_neg (Ne.symm c),sub_self,zero_smul,sub_zero]

end Ancilla

end
end Synthesis
#print axioms Synthesis.Ancilla.mirror_scale
#print axioms Synthesis.Ancilla.pull_mirror
#print axioms Synthesis.Ancilla.mirror_swap
