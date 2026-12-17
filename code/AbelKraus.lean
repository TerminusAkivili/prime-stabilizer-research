import AbelMatrix
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Fidelity (joint power)
variable {J : Type} [Fintype J] {V : J → Type} [∀ j,Fintype (V j)]
  {A : ∀ j, Op X (V j)}

def Balanced {X J : Type} [Fintype X] [Fintype J] {V : J → Type}
    [∀ j,Fintype (V j)] (A : ∀ j, Op X (V j)) :=
  ∀ f g, (∑ j, bracket (A j f) (A j g)) = bracket f g

omit [AddCommGroup X] in
theorem Balanced.total (h : Balanced A) (f : X → ℂ) : (∑ j, mass (A j f))=mass f := by
  simp only [mass_re,← Complex.re_sum,h f f]

omit [AddCommGroup X] in
theorem Balanced.column (h : Balanced A) (x y : X) :
    (∑ j, bracket (A j (point x)) (A j (point y))) = if x=y then 1 else 0 := by
  rw [h _ _]
  by_cases t : x=y <;> simp [bracket,point,t,eq_comm]

omit [AddCommGroup X] in
theorem balance_iff (A : ∀ j, Op X (V j)) :
    Balanced A ↔ ∀ x y, (∑ j, bracket (A j (point x)) (A j (point y))) =
      if x=y then 1 else 0 := by
  refine ⟨Balanced.column,fun h f g => ?_⟩
  have e (j : J) : bracket (A j f) (A j g) =
      ∑ t : X × X, bracket (A j (point t.1)) (A j (point t.2))*(conj (f t.1)*g t.2) := by
    conv_lhs =>
      arg 1;rhs; rw [← delta_sum f]
    conv_lhs =>
      arg 2;rhs; rw [← delta_sum g]
    simp only [map_sum,map_smul,bracket,sum_apply,Pi.smul_apply,smul_eq_mul,
      map_mul,Fintype.sum_prod_type,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [mul_sum]
    exact sum_congr rfl fun z _ => by ring
  simp only [e]
  rw [sum_comm]
  simp only [← sum_mul,h,Fintype.sum_prod_type]
  simp [ite_mul,bracket]

omit [AddCommGroup X] [AddCommGroup Z] in
theorem Balanced.spectator (h : Balanced A) (F G : X × Z → ℂ) :
    (∑ j, bracket (along (A j) F) (along (A j) G))=bracket F G := by
  simp only [bracket,Fintype.sum_prod_type_right]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => h (AbelPauli.column F z) (AbelPauli.column G z)

def batch {J X I : Type} [Fintype I] [Fintype X] {V : J → Type}
    (A : ∀ j, Op X (V j)) (s : I → J) := together (fun i => A (s i))

omit [AddCommGroup X] in
theorem Balanced.batch (h : Balanced A) (I : Type) [Fintype I] :
    Balanced (batch (I:=I) A) := by
  apply (balance_iff _).mpr
  intro x y
  let b (i : I) (j : J) := bracket (A j (point (x i))) (A j (point (y i)))
  have t (s : I → J) :
      bracket (AbelPauli.batch A s (point x)) (AbelPauli.batch A s (point y)) =
        ∏ i, b i (s i) := by
    unfold bracket
    have k (x : I → X) (z : ∀ i, V (s i)) : AbelPauli.batch A s (point x) z =
        ∏ i, A (s i) (point (x i)) (z i) := by
      change matrix (kernel _) (x,z)=_
      rw [op_matrix];rfl
    simp only [k,map_prod,← prod_mul_distrib]
    exact (Fintype.prod_sum (κ:=fun i => V (s i)) (fun i a =>
      conj (A (s i) (point (x i)) a)*A (s i) (point (y i)) a)).symm
  simp only [t]
  rw [← Fintype.prod_sum (κ:=fun _ : I => J) b]
  simp only [b,h.column,Fintype.prod_ite_zero,prod_const_one,← funext_iff]
  split <;> simp_all only

end
end AbelPauli
#print axioms AbelPauli.Balanced.batch
#print axioms AbelPauli.Balanced.spectator
