import PrimeExact

/- Two square graphs give a cubic on every Fourier outcome. The
record is the Fourier value of one redundant square. Its phase is
corrected inside the same Gaussian kernel. -/
open Finset RankTransfer RegisterPath ComplexConjugate Fidelity Postselect Real
open scoped Classical
namespace Qutrit
noncomputable section
local notation "F" => ZMod 3
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod 3) ℂ)
local notation "P" => (ZMod 3 × ZMod 3)
variable {δ : ℝ}

def graph (z : P) : ℂ := if z.1^2=z.2 then 1 else 0

def coeff (x : P × P) (j t : F) := normal F * normal F *
  χ ((x.1.2-x.2.2)*t + (x.1.2-x.1.1^2)*j)

def convertGraph (j : F) : Kernel (P × P) (Triple 3) :=
  fun z => (if (z.1.1.1,z.1.2.1)=(z.2.1,z.2.2.1) then 1 else 0) *
    coeff z.1 j z.2.2.2

theorem coeff_gram (x y : P × P) :
    (∑ j, ∑ t, conj (coeff x j t)*coeff y j t) =
      if (x.1.2-x.2.2,x.1.2-x.1.1^2)=(y.1.2-y.2.2,y.1.2-y.1.1^2) then 1 else 0 := by
  let a := x.1.2-x.2.2
  let b := x.1.2-x.1.1^2
  let c := y.1.2-y.2.2
  let d := y.1.2-y.1.1^2
  let q := conj (normal F)*normal F
  have e (j t : F) : conj (coeff x j t)*coeff y j t =
      q^2 * ((conj (χ (b*j))*χ (d*j))*(conj (χ (a*t))*χ (c*t))) := by
    simp only [coeff,a,b,c,d,q,AddChar.map_add_eq_mul,map_mul]
    ring
  simp only [e,← mul_sum,Coherent.orthogonal χ (ZMod.isPrimitive_stdAddChar 3),
    ← sum_mul]
  have hq : q*Fintype.card F=1 := normal_gram F
  change _ = if (a,b)=(c,d) then 1 else 0
  by_cases h : a=c <;> by_cases k : b=d
  · rw [if_pos h,if_pos k,if_pos (Prod.ext h k)]
    linear_combination (q*Fintype.card F + 1)*hq
  all_goals simp [h,k]

theorem graph_gate : Gate 3 convertGraph := by
  constructor
  · intro j
    apply Gauss.Form.mul
    · apply Gauss.Form.delta <;> intro x y <;> simp
    apply Gauss.Form.mul (Gauss.Form.const _ _)
    apply Gauss.Form.phase
    intro x d
    simp
    ring
  rintro ⟨⟨a,b⟩,c,d⟩ ⟨⟨x,y⟩,z,w⟩
  have e (j : F) :
      (∑ v, conj (convertGraph j (((a,b),(c,d)),v)) * convertGraph j (((x,y),(z,w)),v)) =
      if (a,c)=(x,z) then ∑ t, conj (coeff ((a,b),(c,d)) j t)*coeff ((x,y),(z,w)) j t
      else 0 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,convertGraph,Prod.mk.injEq,ite_and,ite_mul,
      zero_mul,one_mul]
    by_cases h : a=x <;> by_cases k : c=z <;> simp [h,k ]
  simp only [e,← ite_sum_zero,coeff_gram,Prod.mk.injEq]
  by_cases h : a=x <;> by_cases k : c=z <;> simp [h,k]
  by_cases m : b=y <;> simp [m]

end
end Qutrit
#print axioms Qutrit.graph_gate
