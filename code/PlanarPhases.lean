import PlanarDamage
import PlanarCodes
open Finset ComplexConjugate RankTransfer
open scoped BigOperators
namespace Planar
noncomputable section
variable {E J I : Type} [Fintype E] [Fintype J] [Fintype I]

open scoped Classical in
structure Phases (E J : Type) [Fintype J] (o : E) where
  ch : J → E → ℂ
  pivot : ∀ j, ch j o = 1
  orth : ∀ a b, ∑ j, conj (ch j a) * ch j b =
    if a=b then (Fintype.card J:ℂ) else 0

namespace Phases
variable {o : E} (T : Phases E J o)
open scoped Classical

def paired : Phases (E × E) (J × J) (o,o) where
  ch j a := T.ch j.1 a.1 * conj (T.ch j.2 a.2)
  pivot j := by simp [T.pivot]
  orth a b := by
    have e (i j : J) :
        conj (T.ch i a.1*conj (T.ch j a.2)) * (T.ch i b.1*conj (T.ch j b.2)) =
        (conj (T.ch i a.1)*T.ch i b.1) * (conj (T.ch j b.2)*T.ch j a.2) := by
      simp; ring
    rw [Fintype.sum_prod_type]
    simp only [e,← mul_sum,← sum_mul,T.orth,Fintype.card_prod,Nat.cast_mul]
    by_cases ha : a.1=b.1 <;> simp [ha,Prod.ext_iff,eq_comm (a:=b.2),mul_ite]

def power (I : Type) [Fintype I] [DecidableEq I] :
    Phases (I → E) (I → J) (fun _ => o) where
  ch j a := ∏ i, T.ch (j i) (a i)
  pivot j := by simp [T.pivot]
  orth a b := by
    simp only [map_prod,← prod_mul_distrib]
    rw [← Fintype.prod_sum (κ:=fun _ : I => J)
      (fun i j => conj (T.ch j (a i)) * T.ch j (b i))]
    simp only [T.orth]
    by_cases h : a=b
    · simp [h]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      rw [if_neg h,prod_eq_zero (mem_univ i) (if_neg hi)]

def flat {F D : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype D] [DecidableEq D]
    (χ : AddChar F ℂ) (prim : χ.IsPrimitive) : Phases (D → F) (D → F) 0 where
  ch j a := χ (FlatAnchor.dot a j)
  pivot _ := by simp [FlatAnchor.dot]
  orth a b := by simpa using FlatAnchor.orthogonal χ prim a b

theorem parse [Nonempty J] (z : E → ℂ) :
    (𝔼 j, ‖∑ e, T.ch j e * z e‖^2) = ∑ e, ‖z e‖^2 := by
  rw [Fintype.expect_eq_sum_div_card,div_eq_iff (by positivity),mul_comm]
  apply Complex.ofReal_injective
  have batch (a b : E) :
      ∑ j, conj (T.ch j a*z a) * (T.ch j b*z b) =
        if a=b then (Fintype.card J:ℂ)*(conj (z b)*z b) else 0 := by
    have e (j) : conj (T.ch j a*z a) * (T.ch j b*z b) =
        (conj (T.ch j a)*T.ch j b) * (conj (z a)*z b) := by rw [map_mul]; ring
    simp only [e,← sum_mul,T.orth]
    by_cases h : a=b <;> simp [h]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.sq_norm,
    Complex.ofReal_natCast,Complex.normSq_eq_conj_mul_self,map_sum,sum_mul_sum]
  rw [sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  simp only [batch,sum_ite_eq,mem_univ,ite_true]

theorem parse_mass [Nonempty J] (z : E → ℂ) (f : E → I → ℂ) :
    (𝔼 j, mass (fun i => ∑ e, T.ch j e * (z e * f e i))) =
      ∑ e, ‖z e‖^2 * mass (f e) := by
  unfold mass
  rw [expect_sum_comm]
  simp only [T.parse,norm_mul,mul_pow,mul_sum]
  rw [sum_comm]

end Phases

abbrev Cell (Q X : Type) := (Q × Q) × X × X
abbrev MatrixAt (Q X : Type) := Cell Q X → ℂ
abbrev Half (Q X : Type) := Q → X → X → ℂ
variable {Q X : Type} [Fintype Q] [Fintype X]

def join (V U : Half Q X) (c : Cell Q X) : ℂ :=
  ∑ z, V c.1.1 c.2.1 z * conj (U c.1.2 c.2.2 z)

open scoped Classical in
def wire (Q X : Type) (c : Cell Q X) : ℂ :=
  if c.1.1=c.1.2 ∧ c.2.1=c.2.2 then 1 else 0

theorem wire_mass (Q X : Type) [Fintype Q] [Fintype X] :
    mass (wire Q X) = (Fintype.card Q:ℝ)*Fintype.card X := by
  classical
  have e (q r : Q) (x y : X) : ‖wire Q X ((q,r),x,y)‖^2 =
      (if q=r then (1:ℝ) else 0) * (if x=y then 1 else 0) := by
    by_cases h : q=r <;> by_cases hx : x=y <;> simp [wire,h,hx]
  have block (q : Q × Q) : (∑ b : X × X, ‖wire Q X (q,b)‖^2) =
      if q.1=q.2 then (Fintype.card X:ℝ) else 0 := by
    rcases q with ⟨q,r⟩
    rw [Fintype.sum_prod_type]
    by_cases h : q=r <;> simp [e,h]
  unfold mass
  rw [Fintype.sum_prod_type]
  simp only [block]
  simp [Fintype.sum_prod_type]

def superpose {o : E} (T : Phases E J o) (j : J) (y : E → ℂ) (V : E → Half Q X) :
    Half Q X := fun q x z => ∑ e, T.ch j e * y e * V e q x z

def pairW (y : E → ℂ) (e : E × E) := y e.1 * conj (y e.2)

omit [Fintype Q] in
theorem compose_sum {o : E} (T : Phases E J o) (j : J × J) (y : E → ℂ) (V U : E → Half Q X)
    (c : Cell Q X) :
    join (superpose T j.1 y V) (superpose T j.2 y U) c =
      ∑ e : E × E, T.paired.ch j e * (pairW y e * join (V e.1) (U e.2) c) := by
  unfold join superpose
  rw [Fintype.sum_prod_type]
  simp only [map_sum,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp only [mul_sum]
  apply sum_congr rfl
  intro z _
  simp only [Phases.paired,pairW,map_mul]
  ring

end
end Planar
#print axioms Planar.Phases.parse_mass
#print axioms Planar.compose_sum

