import AncWeight
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
namespace Ancilla
variable {X Y : Type} {S : Finset X} {i j : X} {q : ℕ} {v u w : X → ℤ}

variable [Fintype X]

/-- Split the axis as a−b with the same energy on both children and
strictly greater ℓ¹ weight. We reserve q zeros before the parity pairing. -/
theorem split_axis (h : energy v=2*q) (size : 3*q≤Fintype.card X)
    (par : Fintype.card X%2=q%2) (t : weight v<energy v) :
    ∃ a b : X → ℤ,a-b=v ∧ energy a=2*q ∧ energy b=2*q ∧
      weight v<weight a ∧ weight v<weight b := by
  obtain ⟨T,r,g⟩ := spares h size
  have d : Tᶜ.card%2=0 := by rw [card_compl,r];omega
  have k : (∑ i∈Tᶜ,v i^2)=2*q := by
    unfold energy at h
    rw [← sum_add_sum_compl T,
      sum_eq_zero (s:=T) (fun i e => by rw [g i e];norm_num),zero_add] at h
    exact h
  have l : (∑ i∈Tᶜ,|v i|)=weight v := by
    rw [weight,← sum_add_sum_compl T,
      sum_eq_zero (s:=T) (fun i e => by rw [g i e,abs_zero]),zero_add]
  obtain ⟨w,y⟩ := split_pairs v d (by rw [k];omega)
  let a (i : X) := if i∈T then (1:ℤ) else w i
  have m (f : ℤ → ℤ → ℤ) (e : f 1 0=1) :
      ∑ i,f (a i) (v i)=q+∑ i∈Tᶜ,f (w i) (v i) := by
    rw [← sum_add_sum_compl T]
    congr 1
    · rw [sum_congr (g:=fun _ => (1:ℤ)) rfl (fun i b => by simp [a,b,g i b,e])]
      simp [r]
    exact sum_congr rfl fun i b => by rw [show a i=w i from if_neg (mem_compl.mp b)]
  refine ⟨a,a-v,by abel,?_⟩
  unfold Halves at y
  rw [k,l] at y
  simp only [energy,Pi.sub_apply,weight]
  rw [m (fun u _ => u^2) (by simp),m (fun u z => (u-z)^2) (by simp),
    m (fun u _ => |u|) (by simp),m (fun u z => |u-z|) (by simp)]
  rw [h] at t
  unfold weight at y t
  omega

theorem dot (a b : X → ℤ) :
    energy (a-b)=energy a+energy b-2*∑ i,a i*b i := by
  simp only [energy,Pi.sub_apply,← sum_add_distrib,Finset.mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

end Ancilla

end
end Synthesis
#print axioms Synthesis.Ancilla.split_axis
#print axioms Synthesis.Ancilla.dot
