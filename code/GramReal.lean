import SynthLocal
import Mathlib.Analysis.Matrix.PosDef
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace Gram
variable {N I : Type} [Fintype N] [DecidableEq N] [Fintype I]
    {G H : Matrix N N ℝ} {x y : ℝ}

omit [DecidableEq N] in
theorem minimum (f : N → ℝ) (h : ∀ i,0<f i) : ∃ r : ℝ,0<r ∧ ∀ i,r≤f i := by
  by_cases m : (univ:Finset N).Nonempty
  · obtain ⟨i,_,b⟩ := exists_min_image univ f m
    exact ⟨_,h i,fun j => b j (mem_univ _)⟩
  exact ⟨1,one_pos,fun i => (m ⟨i,mem_univ _⟩).elim⟩

omit [Fintype N] in
theorem diagonal_star (f : N → ℝ) : star (diagonal f)=diagonal f := by
  ext i j;rw [star_eq_conjTranspose,conjTranspose_apply,star_trivial,diagonal_apply,
    diagonal_apply]
  by_cases a : i=j
  · subst j;simp
  simp [a,Ne.symm a]

theorem factor (h : G.PosDef) :
    ∃ (r : ℝ) (B : Matrix N N ℝ),0<r ∧ G=Bᴴ*B+r • (1:Matrix N N ℝ) := by
  let a := h.isHermitian
  obtain ⟨r,n,e⟩ := minimum a.eigenvalues h.eigenvalues_pos
  let T := Unitary.conjStarAlgAut ℝ (Matrix N N ℝ) a.eigenvectorUnitary
  let y (i : N) := Real.sqrt (a.eigenvalues i-r)
  have g : diagonal a.eigenvalues=star (diagonal y)*diagonal y+r • (1:Matrix N N ℝ) := by
    rw [diagonal_star,diagonal_mul_diagonal,smul_one_eq_diagonal,diagonal_add]
    apply congrArg diagonal
    funext i;rw [← pow_two,Real.sq_sqrt (sub_nonneg.mpr (e i)),sub_add_cancel]
  refine ⟨r,T (diagonal y),n,?_⟩
  have c : G=T (diagonal a.eigenvalues) := a.spectral_theorem
  rw [c,g,map_add,map_mul,map_star,map_smul,map_one,star_eq_conjTranspose]

def residual (G : Matrix N N ℝ) (B : N → N → ℝ) :=
  Matrix.of (fun i j => G i j-∑ l,B l i*B l j)

def Strict (H : Matrix N N ℝ) :=
  ∀ i,∑ j∈univ.erase i,|H i j|<H i i

theorem approximate (p : ℕ) [Fact p.Prime] (h : G.PosDef) :
    ∃ B : N → N → ℝ,(∀ i j,B i j∈D p) ∧ Strict (residual G B) := by
  let U := ⋂ i : N,{B : N → N → ℝ |
    ∑ j∈univ.erase i,|residual G B i j|<residual G B i i}
  have op : IsOpen U := by
    apply isOpen_iInter_of_finite;intro i
    apply isOpen_lt
    · simp only [residual,Matrix.of_apply];fun_prop
    simp only [residual,Matrix.of_apply];fun_prop
  obtain ⟨r,B,n,e⟩ := factor h
  have v : residual G B=r • (1:Matrix N N ℝ) := by
    ext i j;rw [e]
    simp [residual,Matrix.mul_apply]
  have b : B∈U := by
    refine Set.mem_iInter.mpr fun i => ?_
    change ∑ j∈univ.erase i,|residual G B i j|<residual G B i i
    rw [v,sum_eq_zero]
    · simpa using n
    intro j w
    simp [(mem_erase.mp w).1.symm]
  have d : DenseRange (fun x : D p => x.val) := (SplitSquares.local_dense (locality p)).mono
    (fun _ m => ⟨⟨_,m⟩,rfl⟩)
  have f := DenseRange.piMap (X:=fun _ : N => D p) (Y:=fun _ : N => ℝ)
    (f:=fun _ => (fun x : D p => x.val)) (fun _ => d)
  have k := DenseRange.piMap (X:=fun _ : N => N → D p) (Y:=fun _ : N => N → ℝ)
    (f:=fun _ => (fun v i => (v i).val)) (fun _ => f)
  obtain ⟨_,⟨C,rfl⟩,m⟩ := Dense.exists_mem_open k op ⟨B,b⟩
  exact ⟨_,fun i j => (C i j).property,Set.mem_iInter.mp m⟩

end Gram

end
end Synthesis
#print axioms Synthesis.Gram.factor
#print axioms Synthesis.Gram.approximate
