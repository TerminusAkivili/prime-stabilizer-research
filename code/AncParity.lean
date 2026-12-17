import AncFlat
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
namespace Ancilla
variable {X Y : Type} {S : Finset X} {i j : X} {q : ℕ} {v u w : X → ℤ}

theorem parity (x : ℤ) : x^2%2=x%2 := by
  rw [sq,Int.mul_emod]
  rcases Int.emod_two_eq_zero_or_one x with e|e <;> rw [e] <;> norm_num

theorem partners (v : X → ℤ) (h : S.Nonempty) (a : S.card%2=0)
    (b : (∑ i∈S,v i^2)%2=0) :
    ∃ i∈S,∃ j∈S,i≠j ∧ v i%2=v j%2 := by
  by_cases e : 2<S.card
  · exact exists_ne_map_eq_of_card_lt_of_maps_to (t:={(0:ℤ),1}) (f:=fun i => v i%2)
      (by simpa using e) (by intro i _;simpa using Int.emod_two_eq_zero_or_one (v i))
  have u := card_pos.mpr h
  obtain ⟨i,j,r,w⟩ := card_eq_two.mp (show S.card=2 from by omega)
  rw [w,sum_pair r,Int.add_emod,parity,parity] at b
  exact ⟨i,by simp [w],j,by simp [w],r,by omega⟩

/-- Split a parity-matched pair into two vectors of half the squared norm. -/
theorem halve (x y : ℤ) (h : x%2=y%2) :
    ∃ a b : ℤ,2*(a^2+b^2)=x^2+y^2 ∧ 2*((a-x)^2+(b-y)^2)=x^2+y^2 ∧
      |x|+|y|≤2*(|a|+|b|) ∧ |x|+|y|≤2*(|a-x|+|b-y|) := by
  obtain ⟨a,r⟩ := Int.dvd_of_emod_eq_zero (show (x-y)%2=0 from by omega)
  obtain ⟨b,t⟩ := Int.dvd_of_emod_eq_zero (show (x+y)%2=0 from by omega)
  have u : x=a+b := by omega
  have v : y=b-a := by omega
  have p : |x|≤|a|+|b| := u.symm ▸ abs_add_le _ _
  have q : |y|≤|a|+|b| := by rw [v,add_comm];exact abs_sub _ _
  refine ⟨a,b,?_,?_,by omega,?_⟩
  · rw [u,v];ring
  · rw [u,v];ring
  rw [show a-x= -b from by omega,show b-y=a from by omega,abs_neg,add_comm |b|]
  omega

def Halves (S : Finset X) (v a : X → ℤ) :=
  2*(∑ j∈S,a j^2)=∑ j∈S,v j^2 ∧ 2*(∑ j∈S,(a j-v j)^2)=∑ j∈S,v j^2 ∧
  (∑ j∈S,|v j|)≤2*(∑ j∈S,|a j|) ∧ (∑ j∈S,|v j|)≤2*(∑ j∈S,|a j-v j|)

end Ancilla

end
end Synthesis
#print axioms Synthesis.Ancilla.partners
#print axioms Synthesis.Ancilla.halve
