import AbelKernel
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

variable (e : Y →+ X) (z : X)

def pull : (X → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun f y := f (z+e y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def push : (Y → ℂ) →ₗ[ℂ] (X → ℂ) :=
  kernel (fun t => if t.2=z+e t.1 then 1 else 0)

theorem ray_graph :
    Ray (fun t : Y × X => if t.2=z+e t.1 then (1:ℂ) else 0) := by
  let a := AddMonoidHom.snd Y X - e.comp (AddMonoidHom.fst Y X)
  simpa [a,sub_eq_iff_eq_add] using ray_fiber a z ⟨(0,z),by simp [a]⟩

theorem push_safe : Safe (push e z) := safe_kernel (ray_graph e z)

theorem pull_safe : Safe (pull e z) := by
  have t := safe_kernel (ray_graph e z).swap
  have k : pull e z=kernel (fun t : X × Y => if t.1=z+e t.2 then 1 else 0) := by
    ext f y
    simp [pull,kernel,ite_mul]
  exact k.symm ▸ t

omit [Fintype X] in
theorem push_at (inj : Function.Injective e) (g : Y → ℂ) (y : Y) :
    push e z g (z+e y) = g y := by simp [push,kernel,inj.eq_iff,ite_mul]

omit [Fintype X] in
theorem push_off (g : Y → ℂ) (x : X) (h : ¬∃ y, x=z+e y) : push e z g x = 0 := by
  push Not at h
  simp [push,kernel,h]

omit [Fintype X] in
theorem push_pull (inj : Function.Injective e) (f : X → ℂ) (x : X) :
    push e z (pull e z f) x = if ∃ y, x=z+e y then f x else 0 := by
  split
  · rename_i h;obtain ⟨y,rfl⟩ := h
    rw [push_at e z inj];rfl
  · rename_i h;exact push_off _ _ _ _ h

theorem push_adj (f : X → ℂ) (g : Y → ℂ) :
    bracket f (push e z g) = bracket (pull e z f) g := by
  simp only [bracket,push,kernel,LinearMap.coe_mk,AddHom.coe_mk,mul_sum]
  rw [sum_comm]
  simp [pull,ite_mul,mul_ite]

theorem push_gram (inj : Function.Injective e) (g h : Y → ℂ) :
    bracket (push e z g) (push e z h) = bracket g h := by
  rw [push_adj,show pull e z (push e z g)=g from funext (push_at e z inj g)]

theorem push_mass (inj : Function.Injective e) (g : Y → ℂ) : mass (push e z g)=mass g := by
  apply Complex.ofReal_injective
  rw [← bracket_self,← bracket_self,push_gram e z inj]

/-- A logical label always has a physical representative. -/
theorem logical_label (S : AddSubgroup X) (w : Label S) :
    ∃ u : Label X, u.1∈S ∧ ∀ z f, shift w (pull S.subtype z f) =
      u.2 (-z) • pull S.subtype z (shift u f) := by
  obtain ⟨c,t⟩ := extend w.2
  refine ⟨(w.1.val,c),w.1.property,fun x f => ?_⟩
  funext y
  change w.2 y*f (x+(y+w.1).val) = c (-x)*(c (x+y.val)*f (x+y.val+w.1.val))
  rw [AddChar.map_add_eq_mul,t,← mul_assoc,← mul_assoc,back,one_mul,
    AddSubgroup.coe_add,add_assoc]

omit [Fintype X] in
theorem physical_label (S : AddSubgroup X) (u : Label X) (h : u.1∈S) :
    ∃ w : Label S, ∀ z f, pull S.subtype z (shift u f) =
      u.2 z • shift w (pull S.subtype z f) := by
  refine ⟨(⟨u.1,h⟩,restriction S u.2),fun x f => ?_⟩
  funext y
  change u.2 (x+y.val)*f (x+y.val+u.1) = u.2 x*(u.2 y.val*f (x+(y.val+u.1)))
  rw [AddChar.map_add_eq_mul,mul_assoc,add_assoc]

end
end AbelPauli
#print axioms AbelPauli.push_safe
#print axioms AbelPauli.pull_safe
#print axioms AbelPauli.logical_label
#print axioms AbelPauli.physical_label
