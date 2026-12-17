import ExactFive
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace Example

theorem coords (a b c d e : ℂ) : s ![a,b,c,d,e]=a+b+c+d := rfl
theorem end_coord (a b c d e : ℂ) : ![a,b,c,d,e] (4:Fin 5)=e := rfl

theorem eigenvalues (z : ℂ) :
    (∃ x : Vec,x≠0 ∧ (Bᴴ*B) *ᵥ x=z • x) ↔ z=0 ∨ z=1 ∨ z=4 := by
  constructor
  · rintro ⟨x,n,h⟩
    rw [action] at h
    have a : s x=z*x 0 := congrFun h 0
    have b : s x=z*x 1 := congrFun h 1
    have c : s x=z*x 2 := congrFun h 2
    have d : s x=z*x 3 := congrFun h 3
    have t : x 4=z*x 4 := congrFun h 4
    by_cases r : s x=0
    · by_cases u : z=0
      · exact .inl u
      have l (j : Fin 5) (e : s x=z*x j) : x j=0 :=
        (mul_eq_zero.mp (e.symm.trans r)).resolve_left u
      have v : x 4≠0 := by
        intro f;apply n;funext i
        fin_cases i
        · exact l _ a
        · exact l _ b
        · exact l _ c
        · exact l _ d
        · exact f
      exact .inr (.inl (mul_right_cancel₀ v (t.symm.trans (one_mul _).symm)))
    right;right
    apply mul_right_cancel₀ r
    have k : s x=x 0+x 1+x 2+x 3 := rfl
    linear_combination z*k-a-b-c-d
  rintro (rfl|rfl|rfl)
  · refine ⟨![1,-1,0,0,0],fun e => one_ne_zero (congrFun e 0),?_⟩
    rw [action,coords,end_coord];funext i;fin_cases i <;> norm_num
  · refine ⟨![0,0,0,0,1],fun e => one_ne_zero (congrFun e 4),?_⟩
    rw [action,coords,end_coord];funext i;fin_cases i <;> norm_num
  · refine ⟨![1,1,1,1,0],fun e => one_ne_zero (congrFun e 0),?_⟩
    rw [action,coords,end_coord];funext i;fin_cases i <;> norm_num

end Example

end
end Synthesis
#print axioms Synthesis.Example.eigenvalues
