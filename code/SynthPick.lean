import SynthTable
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

/-- The accepted transcripts are fixed before learning θ. At least one
of them has nonzero proportionality constant for each θ. The map itself
may be zero. -/
def PostMap (s : Bench p) (A : Op X Y) :=
  ∃ (I : Type) (_ : Fintype I) (F : s.Θ → I → Op X Y) (D : Finset I),Net s F ∧
    ∀ θ,(∀ i∈D,∃ z : ℂ,F θ i=z • A) ∧ ∃ i∈D,∃ z : ℂ,z≠0 ∧ F θ i=z • A

theorem PostMap.single (h : Net s F) (i : I) (e : ∀ θ,F θ i=A) : PostMap s A := by
  have t (θ) : F θ i=(1:ℂ) • A := by rw [e,one_smul]
  refine ⟨I,inferInstance,F,{i},h,fun θ => ⟨?_,i,mem_singleton_self _,1,one_ne_zero,t θ⟩⟩
  intro j g;rw [mem_singleton] at g;subst j;exact ⟨_,t θ⟩

theorem Gate.pick (h : Gate s A) : PostMap s A := by
  obtain ⟨I,i,F,q,b⟩ := h
  refine ⟨I,i,F,univ,q,fun θ => ⟨fun j _ => b θ j,?_⟩⟩
  obtain ⟨l,u⟩ := q.exists_record θ (ray_point 0).1
  obtain ⟨z,h⟩ := b θ l
  exact ⟨l,mem_univ _,z,fun a => u (by rw [h,a,zero_smul];rfl),h⟩

theorem PostMap.seq (a : PostMap s A) (b : PostMap s B) : PostMap s (B.comp A) := by
  obtain ⟨I,i,F,C,h,u⟩ := a
  obtain ⟨J,j,G,D,k,v⟩ := b
  have r (θ l t) {a b : ℂ} (g : F θ l=a • A) (d : G θ t=b • B) :
      (G θ t).comp (F θ l)=(a*b) • B.comp A := by
    rw [g,d,LinearMap.comp_smul,LinearMap.smul_comp,smul_smul]
  refine ⟨I×J,inferInstance,_,C ×ˢ D,h.seq k,fun θ => ⟨?_,?_⟩⟩
  · rintro ⟨l,t⟩ d
    obtain ⟨x,y⟩ := mem_product.mp d
    obtain ⟨a,e⟩ := (u θ).1 _ x
    obtain ⟨b,f⟩ := (v θ).1 _ y
    exact ⟨_,r θ l t e f⟩
  obtain ⟨l,x,a,na,e⟩ := (u θ).2
  obtain ⟨t,y,b,nb,f⟩ := (v θ).2
  exact ⟨(l,t),mem_product.mpr ⟨x,y⟩,_,mul_ne_zero na nb,r θ l t e f⟩

theorem PostMap.side (h : PostMap s A) (Z : Type) [AddCommGroup Z] [Fintype Z] :
    PostMap s (extendOp (Z:=Z) A) := by
  obtain ⟨I,i,F,D,h,u⟩ := h
  refine ⟨I,i,_,D,h.side,fun θ => ⟨?_,?_⟩⟩
  · intro j k;obtain ⟨a,e⟩ := (u θ).1 j k
    exact ⟨a,by rw [e];rfl⟩
  obtain ⟨j,k,a,n,e⟩ := (u θ).2
  exact ⟨j,k,a,n,by rw [e];rfl⟩

theorem PostMap.proportional (h : PostMap s A) {T : Op X Y} (nz : z≠0)
    (u : A=z • T) : PostMap s T := by
  obtain ⟨I,i,F,D,h,b⟩ := h
  refine ⟨I,i,F,D,h,fun θ => ⟨?_,?_⟩⟩
  · intro j k;obtain ⟨a,e⟩ := (b θ).1 j k
    exact ⟨a*z,by rw [e,u,smul_smul]⟩
  obtain ⟨j,k,a,n,e⟩ := (b θ).2
  exact ⟨j,k,a*z,mul_ne_zero n nz,by rw [e,u,smul_smul]⟩

theorem PostMap.read (s : Bench p) (x : X) (Y : Type) [AddCommGroup Y] [Fintype Y] :
    PostMap s (rows (Y:=Y) x) := PostMap.single (.free .read) x (fun _ => rfl)

end
end Synthesis
#print axioms Synthesis.PostMap.seq
#print axioms Synthesis.PostMap.side
#print axioms Synthesis.PostMap.proportional
