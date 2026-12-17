import ExactState
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace Example

def f (x : ℚ) := 1-(x-1)/2+(x-1)^3/64
def g (x : ℚ) := 3/4-9*(x-1)/32-(x-1)^2/64+(x-1)^3/64-
  (x-1)^4/4096-(x-1)^5/4096

theorem polynomials (x : ℚ) :
    1-x*f x^2=(x-1)^2*g x ∧ f 4= -5/64 ∧ 4*f 4^2<1 ∧
    g 1=3/4 ∧ 0<g 0 ∧ 0<g 4 := by
  constructor
  · unfold f g;ring
  norm_num [f,g]

/-- The rows in data/isometry.csv, before division by 64. -/
def num : Fin 24 → Fin 5 → ℤ :=
  ![![-5,-5,-5,-5,0],
    ![0,0,0,0,64],
    ![-5,5,0,0,0],
    ![-5,0,5,0,0],
    ![0,-5,5,0,0],
    ![-5,0,0,5,0],
    ![0,-5,0,5,0],
    ![0,0,-5,5,0],
    ![62,0,0,0,0],
    ![12,0,0,0,0],
    ![2,0,0,0,0],
    ![2,0,0,0,0],
    ![0,62,0,0,0],
    ![0,12,0,0,0],
    ![0,2,0,0,0],
    ![0,2,0,0,0],
    ![0,0,62,0,0],
    ![0,0,12,0,0],
    ![0,0,2,0,0],
    ![0,0,2,0,0],
    ![0,0,0,62,0],
    ![0,0,0,12,0],
    ![0,0,0,2,0],
    ![0,0,0,2,0]]

set_option maxHeartbeats 4000000 in
theorem small_gram : ∀ i j : Fin 5,∑ k,num k i * num k j=if i=j then 4096 else 0 := by
  decide

theorem last : ∀ i : Fin 24,num i 4=if i=1 then 64 else 0 := by decide

end Example

end
end Synthesis
#print axioms Synthesis.Example.small_gram
#print axioms Synthesis.Example.polynomials
#print axioms Synthesis.Example.last
