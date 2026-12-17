import FidelityTensor

/- Repeated records are grouped by the fibers of the record string.
The price overhead is paid just once per possible record, including
records of multiplicity zero. -/
open Finset RankTransfer RegisterPath ComplexConjugate
open scoped Classical
namespace Fidelity
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Fintype X] [Fintype Y] [Fintype Z]
    {f : X → ℂ} {g : Y → ℂ} {a b δ : ℝ}

variable {I J : Type} [Fintype I] [Fintype J] {K : J → Kernel X Y}

def parallel (K : J → Kernel X Y) (s : I → J) : Kernel (I → X) (I → Y) :=
  fun z => ∏ i, K (s i) (z.1 i,z.2 i)

omit [AddCommGroup X] [AddCommGroup Y] [Fintype Y] [Fintype J] in
theorem act_parallel (K : J → Kernel X Y) (s : I → J) (f : X → ℂ) :
    act (parallel K s) (power I f) = joint (fun i => act (K (s i)) f) := by
  funext y
  simp only [act,parallel,power,joint,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ:=fun _ : I => X)
    (fun i x => K (s i) (x,y i) * f x)).symm

omit [Fintype X] in
theorem Gate.parallel_gate (h : Gate p K) (I : Type) [Fintype I] :
    Gate p (parallel (I:=I) K) := by
  constructor
  · intro s
    exact Gauss.Form.prod univ (f:=fun z : (I → X) × (I → Y) =>
      fun i => K (s i) (z.1 i,z.2 i)) (fun i _ =>
        (h.gauss (s i)).pull (a:=fun z : (I → X) × (I → Y) => (z.1 i,z.2 i)) (by intro x y; simp))
  intro x x'
  let t (i : I) (j : J) (y : Y) := conj (K j (x i,y))*K j (x' i,y)
  have e (s : I → J) : (∑ y, conj (parallel K s (x,y))*parallel K s (x',y)) =
      ∏ i, ∑ y, t i (s i) y := by
    simp only [parallel,map_prod,← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (κ:=fun _ : I => Y) (fun i y => t i (s i) y)).symm
  simp only [e]
  rw [← Fintype.prod_sum (κ:=fun _ : I => J) (fun i j => ∑ y, t i j y)]
  simp only [t,h.gram,Fintype.prod_ite_zero,prod_const_one,← funext_iff]
  split <;> simp_all only

omit [Fintype J] in
def splitBy (s : I → J) (Y : Type) :
    (I → Y) ≃ ((j : J) → {i // s i=j} → Y) where
  toFun x _ i := x i.1
  invFun y i := y (s i) ⟨i,rfl⟩
  left_inv _ := rfl
  right_inv y := by
    funext j i
    rcases i with ⟨i,rfl⟩
    rfl

theorem power_aux (f : X → ℂ) (D r : ℝ)
    (h : ∀ (A : Type) [Fintype A], Good p δ (power A f) (D*r^Fintype.card A))
    (I : Type) [Fintype I] [i : Fintype (I → X)] :
    Good p δ (power I f) (D*r^Fintype.card I) := by
  convert h I using 1

theorem by_record (s : I → J) (u : J → Y → ℂ) (r D : J → ℝ)
    (h : ∀ j (A : Type) [Fintype A], Good p δ (power A (u j)) (D j*(r j)^Fintype.card A)) :
    Good p δ (joint (fun i => u (s i))) ((∏ j, D j) * ∏ i, r (s i)) := by
  have t := Good.joint_bound J (fun j => {i // s i=j} → Y)
    (fun j => power {i // s i=j} (u j)) (fun j => D j*r j^Fintype.card {i // s i=j})
    (fun j => power_aux _ _ _ (h j) {i // s i=j})
  have e (v : J → ℝ) : (∏ j, v j ^ Fintype.card {i // s i=j}) = ∏ i, v (s i) := by
    rw [← Fintype.prod_fiberwise s (fun i => v (s i))]
    refine prod_congr rfl (fun j _ => ?_)
    rw [← card_univ,← prod_const]
    exact prod_congr rfl (fun i _ => by rw [i.property])
  rw [Finset.prod_mul_distrib,e] at t
  refine t.pull (splitBy s Y) (by intro x y; funext j i; simp [splitBy]) (fun x => ?_)
  rw [joint,← Fintype.prod_fiberwise s (fun i => u (s i) (x i))]
  refine prod_congr rfl (fun j _ => prod_congr rfl (fun i _ => ?_))
  simp [splitBy,i.property]

theorem Gate.stable [Module (ZMod p) X] (h : Gate p K) {r : J → ℝ}
    (hu : ∀ j, Stable p δ (act (K j) f) (r j)) : Stable p δ f (∑ j, r j) := by
  choose D hD hU using fun j => (hu j).2
  refine ⟨sum_nonneg (fun j _ => (hu j).1),∏ j, D j,prod_pos (fun j _ => hD j),?_⟩
  intro I _
  have ht (s : I → J) : Good p δ (act (parallel K s) (power I f))
      ((∏ j, D j) * ∏ i, r (s i)) := by
    rw [act_parallel]
    exact by_record s (fun j => act (K j) f) r D hU
  have e := (h.parallel_gate I).good ht
  rw [← Finset.mul_sum,← Fintype.prod_sum (κ:=fun _ : I => J) (fun _ j => r j),
    prod_const,card_univ] at e
  exact e

end
end Fidelity
#print axioms Fidelity.Gate.stable
