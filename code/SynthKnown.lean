import SynthRatio
import SynthPost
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

theorem project_eval (s : Bench p) {u : s.V → ℂ} (a : ∀ θ,s.state θ=u)
    {i : s.V} (e : u i≠0) : Sufficient s (sourceField p u i) := by
  intro X Y _ _ _ _ A d g h
  obtain ⟨n,z,v,b,k,l⟩ := homogeneous e h
  let D (x : (X × (Fin n → s.V)) × Y) := v (x.1.1,x.2) x.1.2
  have r : PostMap s (kernel D) := PostMap.field s (both d (multi s.elementary (Fin n))) g
    (fun x => by rw [op_matrix];exact k _ _)
  have t : PostMap s (attach (X:=X) (copies n u)) :=
    PostMap.single (.load n) () (fun θ => by rw [a])
  refine (t.seq r).proportional b (basis_ext fun x => ?_)
  funext y
  change (∑ j : X × (Fin n → s.V),D (j,y)*(point x j.1*copies n u j.2)) = z*matrix A (x,y)
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem x (mem_univ _)]
  · simpa [D,point] using l (x,y)
  intro t _ q;simp [point,q]

def known (e : Elementary p X) (m : mass f=1) (g : ¬Ray f) : Bench p where
  Θ := Unit
  V := X
  elementary := e
  state := fun _ => f
  unit _ := m
  ready := supply _ e (fun _ => m) (fun _ => g)

def universal (e : Elementary p X) : Bench p where
  Θ := {f : X → ℂ // mass f=1 ∧ ¬Ray f}
  V := X
  elementary := e
  state t := t.val
  unit t := t.property.1
  ready := supply _ e (fun t => t.property.1) (fun t => t.property.2)

structure FieldModel (s : Bench p) (L : Subfield ℂ) : Prop where
  sufficient : Sufficient s L
  inclusion : K p ≤ L
  test : ∃ θ,Over L (s.state θ)

theorem known_field (e : Elementary p X) (m : mass f=1) (g : ¬Ray f) {i : X} (b : f i≠0) :
    FieldModel (known e m g) (sourceField p f i) :=
  ⟨project_eval (known e m g) (u:=f) (fun _ => rfl) b,source_le _ _ _,(),source_over p b⟩

theorem known_base (e : Elementary p X) (m : mass f=1) (g : ¬Ray f) (h : Over (K p) f) :
    FieldModel (known e m g) (K p) := ⟨over_base _,le_rfl,(),h⟩

theorem univ_field [Nontrivial X] (e : Elementary p X) : FieldModel (universal e) (K p) := by
  obtain ⟨x,y,n⟩ := exists_pair_ne X
  let f (z : X) : ℂ := if z=x then 1 else if z=y then 2 else 0
  have a : f x=1 := by simp [f]
  have b : f y=2 := by simp [f,n.symm]
  have nz : f≠0 := fun g => one_ne_zero (a.symm.trans (congrFun g x))
  have q : ¬Ray f := by
    intro t
    have h := t.flat_abs (x:=x) (y:=y) (by simp [a]) (by simp [b])
    norm_num [a,b] at h
  have d : ¬Ray (Weyl.normalize f) :=
    fun h => q (by simpa only [Weyl.restore] using h.scale (Weyl.amp_ne nz))
  refine ⟨over_base _,le_rfl,⟨_,Weyl.unit nz,d⟩,_,Weyl.amp_ne nz,fun j => ?_⟩
  change (Weyl.amplitude f • Weyl.normalize f) j∈K p
  rw [Weyl.restore]
  unfold f
  split_ifs <;> simp

end
end Synthesis
#print axioms Synthesis.project_eval
#print axioms Synthesis.known_field
#print axioms Synthesis.univ_field
