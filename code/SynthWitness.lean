import SynthNecessary
import EmbeddingTest
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}

open AllOutcomes FieldReturn
open scoped InnerProductSpace
variable {X Y : Type} [Fintype X] {c : X → ℂ} {t : Y → ℂ}

def Witness (L : Subfield ℂ) (c : X → ℂ) (z : ℂ) :=
  ∃ A : X → X → ℂ, (∀ i j,A i j∈L) ∧
    (∀ i,∑ j,A i j*c j=z*c i) ∧ ∀ i,∑ j,conj (A j i)*c j=conj z*c i

theorem in_multiplier {A : X → X → ℂ} (g : ∀ i j,A i j∈L)
    (e : ∀ i,∑ j,A i j*c j=z*c i) : z ∈ Multiplier L c :=
  (stable_by_rows L c z).mpr fun i => ⟨fun j => ⟨_,g i j⟩,e i⟩

theorem paired (cc : ∀ a∈L,conj a∈L) (h : Witness L c z) :
    z∈Multiplier L c ∧ conj z∈Multiplier L c := by
  obtain ⟨A,g,e,d⟩ := h
  exact ⟨in_multiplier g e,in_multiplier (A:=fun i j => conj (A j i))
    (fun i j => cc _ (g j i)) d⟩

set_option maxHeartbeats 750000 in
theorem from_normal (cc : ∀ a∈L,conj a∈L) (a : Multiplier L c)
    (h : AllOutcomes.Normal (V:=hull L c) (rep L c a)) : Witness L c a.val := by
  let T := operator L c a
  have o := operator_mem L c cc a
  have e := eigen L c a
  have d := adjoint_eigen T (vector c) a.val (extend_normal _ h) e
  refine ⟨fun i j => T (EuclideanSpace.basisFun X ℂ j) i,fun i j => o _ (basic L j) i,?_,?_⟩
  · intro i
    exact (columns L o (vector c) i).trans (congrArg (fun u : Space X => u i) e)
  · intro i
    rw [LinearMap.star_eq_adjoint] at d
    have q := LinearMap.adjoint_inner_right T (EuclideanSpace.single i 1) (vector c)
    rw [d,EuclideanSpace.inner_single_left,map_one,one_mul,EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct] at q
    simp only [EuclideanSpace.basisFun_apply]
    exact (sum_congr rfl fun _ _ => mul_comm _ _).trans q.symm

theorem normal_of_eq {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (A B : End ℂ V) (comm : Commute B A)
    (eq : ∀ x y, ⟪B x,y⟫_ℂ=⟪x,A y⟫_ℂ) : AllOutcomes.Normal A := by
  rw [AllOutcomes.Normal,isStarNormal_iff,LinearMap.star_eq_adjoint,
    ← (LinearMap.eq_adjoint_iff B A).mpr eq]
  exact comm

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1600000 in
theorem Witness.normal (cc : ∀ a∈L,conj a∈L) (h : Witness L c z) :
    ∃ a : Multiplier L c,a.val=z ∧ AllOutcomes.Normal (V:=hull L c) (rep L c a) := by
  obtain ⟨m,n⟩ := paired cc h
  obtain ⟨A,g,e,d⟩ := h
  let a : Multiplier L c := ⟨z,m⟩
  let b : Multiplier L c := ⟨conj z,n⟩
  have ea (v : hull L c) (i) : (rep L c a v).val i = ∑ j,A i j*v.val j :=
    lift_rows L c a (fun i j => ⟨_,g i j⟩) e v i
  have eb (v : hull L c) (i) : (rep L c b v).val i = ∑ j,conj (A j i)*v.val j :=
    lift_rows L c b (fun i j => ⟨_,cc _ (g j i)⟩) d v i
  refine ⟨a,rfl,?_⟩
  apply normal_of_eq (V:=hull L c) (representation L c a) (representation L c b)
  · exact (Commute.all b a).map (representation L c)
  ·
    intro x y
    change ⟪(rep L c b x).val,y.val⟫_ℂ=⟪x.val,(rep L c a y).val⟫_ℂ
    rw [inner,inner]
    simp only [RankTransfer.bracket,ea,eb,map_sum,map_mul,starRingEnd_self_apply,
      sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring


theorem normal_iff (cc : ∀ a∈L,conj a∈L) : NormalTest L c t ↔ ∀ i,Witness L c (t i) := by
  constructor
  · intro h i
    obtain ⟨a,e,g⟩ := h i
    rw [← e];exact from_normal cc a g
  exact fun h i => (h i).normal cc

end
end Synthesis
#print axioms Synthesis.normal_iff
#print axioms Synthesis.paired
