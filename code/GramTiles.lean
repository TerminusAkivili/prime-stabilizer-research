import GramReal
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace Gram
variable {N I : Type} [Fintype N] [DecidableEq N] [Fintype I]
    {G H : Matrix N N ℝ} {x y : ℝ}

def Factors (p : ℕ) {N : Type} (G : Matrix N N ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (B : I → N → ℝ),
    (∀ i j,B i j∈D p) ∧ (∀ i j,G i j=∑ l,B l i*B l j)

omit [Fintype N] [DecidableEq N] [Fact p.Prime] in
theorem Factors.zero : Factors p (0:Matrix N N ℝ) :=
  ⟨Empty,inferInstance,0,fun i => i.elim,by simp⟩

omit [Fintype N] [DecidableEq N] [Fact p.Prime] in
theorem Factors.add (a : Factors p G) (b : Factors p H) : Factors p (G+H) := by
  obtain ⟨I,i,V,g,h⟩ := a;obtain ⟨J,j,W,q,d⟩ := b
  refine ⟨I⊕J,inferInstance,Sum.elim V W,?_,fun x y => ?_⟩
  · rintro (k|k);exact g _;exact q _
  rw [Matrix.add_apply,h,d,Fintype.sum_sum_type];rfl

omit [Fintype N] [DecidableEq N] [Fact p.Prime] in
theorem Factors.sum {T : I → Matrix N N ℝ} (h : ∀ i,Factors p (T i)) :
    Factors p (∑ i,T i) := by
  suffices ∀ s : Finset I,Factors p (∑ i∈s,T i) from this _
  intro s;induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact zero
  | insert i s hi a => rw [sum_insert hi];exact (h i).add a

omit [Fintype N] [DecidableEq N] in
theorem weight (m : x∈D p) (n : 0≤x) (v : N → ℝ) (u : ∀ i,v i∈D p)
    (e : ∀ i j,G i j=x*v i*v j) : Factors p G := by
  obtain ⟨r,a,k,b⟩ := SplitSquares.scalar_squares (locality p) _ m n
  refine ⟨Fin r,inferInstance,fun _ i => a*v i,fun _ i => (D p).mul_mem k (u i),
    fun i j => ?_⟩
  rw [e,b,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring

def block (i j : N) (x : ℝ) := Matrix.of fun a b => if i=a then if j=b then x else 0 else 0

def tile (i j : N) (x : ℝ) :=
  block i i |x| + block j j |x| + block i j x + block j i x

def atSite (i t : N) : ℝ := if i=t then 1 else 0

omit [Fintype N] [Fact p.Prime] in
theorem atSite_mem (i t : N) : atSite i t∈D p := by unfold atSite;split <;> simp

omit [Fintype N] in
theorem diagonal (i : N) (m : x∈D p) (n : 0≤x) : Factors p (block i i x) := by
  refine weight m n (atSite i) (atSite_mem _) (fun a b => ?_)
  simp [block,atSite];split_ifs <;> rfl

omit [Fintype N] in
theorem two_sites (i j : N) (m : x∈D p) : Factors p (tile i j x) := by
  rcases le_total 0 x with h|h
  · refine weight m h (atSite i + atSite j)
      (fun t => (D p).add_mem (atSite_mem _ _) (atSite_mem _ _)) (fun a b => ?_)
    simp only [tile,block,atSite,Matrix.add_apply,Matrix.of_apply,Pi.add_apply,abs_of_nonneg h]
    split_ifs <;> ring
  refine weight ((D p).neg_mem m) (neg_nonneg.mpr h) (atSite i-atSite j)
    (fun t => (D p).sub_mem (atSite_mem _ _) (atSite_mem _ _)) (fun a b => ?_)
  simp only [tile,block,atSite,Matrix.add_apply,Matrix.of_apply,Pi.sub_apply,abs_of_nonpos h]
  split_ifs <;> ring

end Gram

end
end Synthesis
#print axioms Synthesis.Gram.Factors.sum
#print axioms Synthesis.Gram.diagonal
#print axioms Synthesis.Gram.two_sites
