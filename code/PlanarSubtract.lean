import PlanarPhases
open Finset ComplexConjugate RankTransfer Amplification
open scoped BigOperators Classical
namespace Planar
noncomputable section
variable {E J Q X : Type} [Fintype E] [Fintype J] [Fintype X] {o : E}
variable (T : Phases E J o) (j : J × J) (y : E → ℂ) (V U : E → Half Q X)

def full := join (superpose T j.1 y V) (superpose T j.2 y U)

abbrev Select (Q E : Type) := Q × Q → E × E → Prop

def term (e : E × E) (c : Cell Q X) :=
  T.paired.ch j e * (pairW y e * join (V e.1) (U e.2) c)

def kept (pick : Select Q E) (c : Cell Q X) :=
  ∑ e, if c.1.1 ≠ c.1.2 ∧ pick c.1 e then term T j y V U e c else 0

def loose (o : E) (pick : Select Q E) (q : Q × Q) (e : E × E) : Prop :=
  if q.1 = q.2 then e ≠ (o,o) else ¬pick q e

def leftover (o : E) (pick : Select Q E) (e : E × E) (c : Cell Q X) :=
  if loose o pick c.1 e then join (V e.1) (U e.2) c else 0

def Aligned (o : E) : Prop := ∀ q x u, join (V o) (U o) ((q,q),x,u) =
    if x=u then 1 else 0

theorem subtract (hy : y o=1) (ideal : Aligned V U o) (pick : Select Q E) :
    full T j y V U - kept T j y V U pick - wire Q X =
      fun c => ∑ e, T.paired.ch j e * (pairW y e * leftover V U o pick e c) := by
  funext c
  rcases c with ⟨⟨q,r⟩,x,u⟩
  let c : Cell Q X := ((q,r),x,u)
  have hit : (if q=r then term T j y V U (o,o) c else 0) = wire Q X c := by
    by_cases h : q=r
    · subst r
      simp [c,term,T.paired.pivot,pairW,hy,ideal q x u,wire]
    · simp [c,h,wire]
  change full T j y V U c - kept T j y V U pick c - wire Q X c = _
  have d : wire Q X c = ∑ e : E × E,
      if e=(o,o) then (if q=r then term T j y V U e c else 0) else 0 := by simp [hit]
  rw [full,compose_sum,kept,d,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h : q=r
  · by_cases z : e=(o,o) <;> simp [c,term,leftover,loose,h,z]
  · by_cases u' : pick (q,r) e <;> simp [c,term,leftover,loose,h,u']

variable [Fintype Q]

theorem mean_subtraction [Nonempty J] (hy : y o=1) (ideal : Aligned V U o)
    (pick : Select Q E) :
    (𝔼 j, distanceSq (wire Q X) (full T j y V U - kept T j y V U pick)) =
      ∑ e, ‖pairW y e‖^2 * mass (leftover V U o pick e) := by
  have swap (x y : MatrixAt Q X) : distanceSq x y = mass (y-x) := by
    unfold distanceSq
    simp [mass,norm_sub_rev]
  simp only [swap,subtract T _ y V U hy ideal pick]
  exact T.paired.parse_mass (pairW y) (leftover V U o pick)

omit [Fintype J] [Fintype X] [Fintype Q] in
theorem pivot_mass (hy : y o = 1) : mass y = 1+distanceSq y (delta o) := by
  have e (i) : ‖y i‖^2 = (if i=o then (1:ℝ) else 0)+‖(y-delta o) i‖^2 := by
    by_cases h : i=o <;> simp [h,hy,delta]
  unfold distanceSq
  change (∑ i, ‖y i‖^2) = _
  simp only [e,sum_add_distrib,sum_ite_eq',mem_univ,if_true,mass]

omit [Fintype J] [Fintype X] [Fintype Q] in
theorem pairs_mass : (∑ e, ‖pairW y e‖^2) = mass y ^ 2 := by
  rw [Fintype.sum_prod_type,sq]
  simp only [pairW,norm_mul,RCLike.norm_conj,mul_pow,mass,← mul_sum,← sum_mul]
end
end Planar
#print axioms Planar.mean_subtraction

