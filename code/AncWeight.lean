import AncHalve
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
namespace Ancilla
variable {X Y : Type} {S : Finset X} {i j : X} {q : ℕ} {v u w : X → ℤ}

variable [Fintype X]

def energy (v : X → ℤ) := ∑ i,v i^2
def weight (v : X → ℤ) := ∑ i,|v i|
def used (v : X → ℤ) := univ.filter fun i => v i≠0

theorem integer_le (x : ℤ) : |x|≤x^2 := by
  rw [← sq_abs]
  by_cases h : |x|=0
  · rw [h];simp
  have : 1≤|x| := by have := abs_nonneg x;omega
  nlinarith

theorem weight_le (v : X → ℤ) : weight v≤energy v :=
  sum_le_sum fun i _ => integer_le (v i)

theorem used_le (v : X → ℤ) : ((used v).card:ℤ)≤weight v := by
  have a (i : X) (h : i∈used v) : (1:ℤ)≤|v i| := by
    have e := abs_pos.mpr (mem_filter.mp h).2;omega
  calc
    _ = ∑ _∈used v,(1:ℤ) := by simp
    _ ≤ ∑ i∈used v,|v i| := sum_le_sum a
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)

theorem maximal (h : weight v=energy v) :
    (∀ i∈used v,v i=1 ∨ v i= -1) ∧ ((used v).card:ℤ)=energy v := by
  have r := (sum_eq_sum_iff_of_le (s:=univ) (fun i _ => integer_le (v i))).mp h
  have b (i) (k : i∈used v) : |v i|=1 := by
    have u := r i (mem_univ i)
    have l := abs_pos.mpr (mem_filter.mp k).2
    rw [← sq_abs] at u
    nlinarith
  refine ⟨fun i k => abs_eq (by decide : (0:ℤ)≤1) |>.mp (b i k),?_⟩
  rw [← h,weight,← sum_subset (subset_univ (used v)) (by
    intro i _ e;have k : v i=0 := by simpa [used] using e
    simp [k]),sum_congr rfl b]
  simp

theorem spares (h : energy v=2*q) (a : 3*q≤Fintype.card X) :
    ∃ T : Finset X,T.card=q ∧ ∀ i∈T,v i=0 := by
  have u := used_le v
  have g := weight_le v
  have b : q≤(used v)ᶜ.card := by rw [card_compl];omega
  obtain ⟨T,t,k⟩ := exists_subset_card_eq b
  exact ⟨T,k,fun i w => by simpa [used] using mem_compl.mp (t w)⟩

end Ancilla

end
end Synthesis
#print axioms Synthesis.Ancilla.weight_le
#print axioms Synthesis.Ancilla.maximal
#print axioms Synthesis.Ancilla.spares
