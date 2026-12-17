import ExactSmall
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace Example

def V : Matrix (Fin 24) (Fin 5) ℂ := Matrix.of fun i j => (num i j:ℂ)/64
def B : Matrix (Fin 2) (Fin 5) ℂ := Matrix.of fun i j =>
  if j=4 then (if i=0 then 0 else 1) else (if i=0 then 1 else 0)

theorem dyadic : InRing 2 V := by
  have a : (64:ℂ)⁻¹∈ringP 2 := by
    have h := (ringP 2).pow_mem (inverse_R 2) 6
    norm_num [inv_pow] at h
    simpa only [one_div] using h
  intro i j
  rw [V,Matrix.of_apply,div_eq_mul_inv]
  exact (ringP 2).mul_mem (by simp) a

theorem isometry : Vᴴ*V=1 := by
  ext i j
  have h : ∑ k,(num k i:ℂ)*(num k j:ℂ)=if i=j then 4096 else 0 := by
    simpa using congrArg (fun u : ℤ => (u:ℂ)) (small_gram i j)
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [conjTranspose_apply,V,Matrix.of_apply,Complex.star_def,map_div₀,
    map_intCast,map_ofNat,div_mul_div_comm,← sum_div,h]
  split <;> norm_num

abbrev Vec := Fin 5 → ℂ
def s (x : Vec) := x 0+x 1+x 2+x 3

theorem image (x : Vec) : B *ᵥ x=![s x,x 4] := by
  funext i;fin_cases i <;> simp [mulVec,dotProduct,B,Fin.sum_univ_succ,s]
  ring

theorem action (x : Vec) :
    (Bᴴ*B) *ᵥ x=![s x,s x,s x,s x,x 4] := by
  rw [← mulVec_mulVec,image]
  funext i;fin_cases i <;> simp [mulVec,dotProduct,B,Fin.sum_univ_succ]

theorem fixed (x : Vec) (h : (Bᴴ*B) *ᵥ x=x) :
    V *ᵥ x=fun i => if i=0 then (B *ᵥ x) 0 else if i=1 then (B *ᵥ x) 1 else 0 := by
  rw [action] at h
  have a : s x=x 0 := congrFun h 0
  have b : s x=x 1 := congrFun h 1
  have c : s x=x 2 := congrFun h 2
  have d : s x=x 3 := congrFun h 3
  have u : s x=0 := by
    have t : s x=x 0+x 1+x 2+x 3 := rfl
    linear_combination (a+b+c+d-t)/3
  rw [image,u]
  funext i
  change (∑ j,V i j*x j)=_
  rw [sum_eq_single (4:Fin 5)]
  · rw [V,Matrix.of_apply,last]
    by_cases e : i=1
    · subst i;norm_num
    simp [e]
  · intro j _ hj
    have zero : x j=0 := by
      fin_cases j
      · exact a.symm.trans u
      · exact b.symm.trans u
      · exact c.symm.trans u
      · exact d.symm.trans u
      · exact (hj rfl).elim
    rw [zero,mul_zero]
  · simp

end Example

end
end Synthesis
#print axioms Synthesis.Example.dyadic
#print axioms Synthesis.Example.isometry
#print axioms Synthesis.Example.action
#print axioms Synthesis.Example.fixed
