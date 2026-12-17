import SynthBorn
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {I J M X Y Z : Type} [Fintype I] [Fintype J] [Fintype M]
    [Fintype X] [Fintype Y] [Fintype Z] {f g : X → ℂ} {A : Op X Y} {B : Op Y Z}
    {F : I → Op X Y} {G : J → Op Y Z}

omit [Fintype X] in
theorem Over.mono (h : Over L f) {E : Subfield ℂ} (e : L≤E) : Over E f := by
  obtain ⟨a,b,c⟩ := h
  exact ⟨a,b,fun i => e (c i)⟩

omit [Fintype X] in
theorem Over.of_mem (e : ∀ i,f i∈L) : Over L f := ⟨1,one_ne_zero,by simpa⟩

omit [Fintype X] in
theorem Dens.of_mem (e : ∀ i,f i∈ringP p) : Dens (ringP p) f :=
  fun _ _ => (ringP p).mul_mem (e _) (ring_star (e _))

omit [Fintype Y] in
theorem entry_sum (A : Op X Y) (f : X → ℂ) (y : Y) :
    A f y=∑ x,matrix A (x,y)*f x := by
  conv_lhs => rw [← matrix_op A]
  rfl

omit [Fintype Y] in
theorem Over.apply (h : Over L (matrix A)) (d : Over L f) : Over L (A f) := by
  obtain ⟨a,u,e⟩ := h
  obtain ⟨b,v,g⟩ := d
  refine ⟨a*b,mul_ne_zero u v,fun y => ?_⟩
  rw [entry_sum,mul_sum];apply L.sum_mem
  intro x _;rw [mul_mul_mul_comm];exact L.mul_mem (e _) (g _)

omit [Fintype X] [Fintype Z] in
theorem Over.comp (h : Over L (matrix B)) (d : Over L (matrix A)) :
    Over L (matrix (B.comp A)) := by
  obtain ⟨a,u,e⟩ := h
  obtain ⟨b,v,g⟩ := d
  refine ⟨a*b,mul_ne_zero u v,fun i => ?_⟩
  change _ * B (A (point i.1)) i.2 ∈ L
  rw [entry_sum B,mul_sum];apply L.sum_mem
  intro x _;rw [mul_mul_mul_comm];exact L.mul_mem (e _) (g (i.1,x))

omit [Fintype X] [Fintype Z] in
theorem Dens.comp (h : Dens R (matrix B)) (d : Dens R (matrix A)) :
    Dens R (matrix (B.comp A)) := by
  intro i j
  change B (A (point i.1)) i.2 * conj (B (A (point j.1)) j.2) ∈ R
  rw [entry_sum B,entry_sum B,map_sum,sum_mul_sum]
  exact R.sum_mem fun a _ => R.sum_mem fun b _ => by
    rw [map_mul,mul_mul_mul_comm];exact R.mul_mem (h _ _) (d (i.1,a) (j.1,b))

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem side_entry (A : Op X Y) (i : X × Z) (j : Y × Z) :
    matrix (extendOp A) (i,j)=if j.2=i.2 then matrix A (i.1,j.1) else 0 := by
  change A (AbelPauli.column (point i) j.2) j.1=_
  have k : AbelPauli.column (point i) j.2=if j.2=i.2 then point i.1 else 0 := by
    funext x;by_cases h : j.2=i.2 <;> simp [AbelPauli.column,point,Prod.ext_iff,h]
  rw [k];split
  · rfl
  simp

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem Over.side (h : Over L (matrix A)) : Over L (matrix (extendOp (Z:=Z) A)) := by
  obtain ⟨c,b,k⟩ := h
  refine ⟨c,b,fun ⟨i,j⟩ => ?_⟩
  rw [side_entry];split
  · exact k _
  simp

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem Dens.side (h : Dens R (matrix A)) : Dens R (matrix (extendOp (Z:=Z) A)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [side_entry,side_entry];split_ifs
  · exact h _ _
  all_goals simp

end
end Synthesis
#print axioms Synthesis.Over.comp
#print axioms Synthesis.Dens.comp
#print axioms Synthesis.Over.side
#print axioms Synthesis.Dens.side
