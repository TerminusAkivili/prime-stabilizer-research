import QuadraticEnough
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
namespace Qubit
open Weyl (Register)
open Complex
variable {d l : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

theorem two_case :
    (∃ c : Register 2 1 → ℂ,mass c=1 ∧ Attains c 2 (3/4)) ∧
    IsLeast {n | Herald 2 n} 1 ∧ ¬∃ n,Sure 2 n := by
  have g := exact_trial (by decide : 0<2) Nat.prime_two.squarefree
    (by decide : length 2≤1) (by decide : 2+1≤2^2)
  refine ⟨by norm_num at g;exact g,(quadratic (by decide) Nat.prime_two.squarefree).1,?_⟩
  rintro ⟨_,h⟩
  obtain ⟨l,e⟩ := h.power
  by_cases q : l≤1
  · interval_cases l <;> norm_num at e
  have t := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤l from by omega)
  omega

theorem three_case :
    IsLeast {n | Herald 3 n} 1 ∧ IsLeast {n | Sure 3 n} 1 := by
  have a := quadratic (by decide : 1<3) Nat.prime_three.squarefree
  exact ⟨a.1,a.2.2 (a.2.1.mpr ⟨2,rfl⟩)⟩

theorem seven_case :
    IsLeast {n | Herald 7 n} 2 ∧ IsLeast {n | Sure 7 n} 2 := by
  have a := quadratic (by decide : 1<7) (by decide : Nat.Prime 7).squarefree
  exact ⟨a.1,a.2.2 (a.2.1.mpr ⟨3,rfl⟩)⟩

end Qubit

end
end Synthesis
#print axioms Synthesis.Qubit.two_case
#print axioms Synthesis.Qubit.three_case
#print axioms Synthesis.Qubit.seven_case
