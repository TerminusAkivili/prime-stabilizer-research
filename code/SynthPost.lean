import SynthErase
import SynthCyclotomic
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

open Weyl (Register)

theorem reg (p n : ℕ) [Fact p.Prime] : Elementary p (Register p n) := p_torsion p

theorem PostMap.field (s : Bench p) (e : Elementary p X) (d : Elementary p Y)
    (h : ∀ i,matrix A i∈K p) : PostMap s A := by
  obtain ⟨m,n,a,u,k,b⟩ := words h
  let v (t : X × Register p n × Y) := a (t.1,t.2.2) t.2.1
  have q := (PostMap.sparse s e (both (reg p n) d) (v:=v)
    (fun t => k _ _)).seq (PostMap.erase s (Register p n) Y)
  refine q.proportional (z:=(m:ℂ)) (by exact_mod_cast u.ne') (basis_ext fun x => ?_)
  funext y
  change ∑ j,matrix (kernel v) (x,j,y)=(m:ℂ)*matrix A (x,y)
  rw [op_matrix];exact b (x,y)

theorem PostMap.produce {c : X → ℂ} {t : Y → ℂ} {T : Op X (Y×X)} (h : PostMap s T)
    (n : c≠0) (u : t≠0) (g : z≠0) (e : T c=z • pair t c) : Produce s c t false := by
  obtain ⟨I,i,F,D,h,k⟩ := h
  refine ⟨I,i,F,D,h,by simp,fun θ => ⟨?_,?_⟩⟩
  · intro j l;obtain ⟨a,b⟩ := (k θ).1 j l
    exact ⟨a*z,by rw [b,LinearMap.smul_apply,e,smul_smul]⟩
  obtain ⟨j,l,a,v,b⟩ := (k θ).2
  exact ⟨j,l,by rw [b,LinearMap.smul_apply,e];exact smul_ne_zero v (smul_ne_zero g (pair_ne u n))⟩

def Sufficient (s : Bench p) (L : Subfield ℂ) :=
  ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
    {A : Op X Y},Elementary p X → Elementary p Y → (∀ i,matrix A i∈L) → PostMap s A

theorem over_base (s : Bench p) : Sufficient s (K p) :=
  by intro X Y _ _ _ _ T;exact PostMap.field s

theorem Sufficient.succeed {c : X → ℂ} {t : Y → ℂ}
    (h : Sufficient s L) (e : Elementary p X) (d : Elementary p Y)
    (n : c≠0) (u : t≠0) (k : FieldReturn.Returns L c t) : Produce s c t false := by
  obtain ⟨z,v,M,b⟩ := k
  let D (x : X×Y×X) := (M x.2.1 x.2.2 x.1).val
  have q : PostMap s (kernel D) := h e (both d e) (fun x => by
    rw [op_matrix];exact (M _ _ _).property)
  apply q.produce n u v
  funext ⟨j,i⟩
  exact (b j i).trans (mul_assoc _ _ _)

end
end Synthesis
#print axioms Synthesis.PostMap.field
#print axioms Synthesis.Sufficient.succeed
