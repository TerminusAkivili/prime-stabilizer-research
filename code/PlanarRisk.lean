import PlanarRecords
open Finset Real RankTransfer
open scoped BigOperators Classical
namespace Planar
noncomputable section

def risk (m n t : ℕ) (D : ℝ) := prefactor n t ^ 2 * (((m:ℝ)+1)*exp (-(m:ℝ)*D))

theorem risk_pos (m n t : ℕ) (D : ℝ) : 0 < risk m n t D := by
  unfold risk prefactor
  positivity

variable {K E C Z Q X J : Type} {m b : ℕ}
  [Fintype K] [DecidableEq K] [Fintype E] [DecidableEq E] [Zero E]
  [Fintype C] [Fintype Z] [Fintype Q] [Fintype X] [Fintype J]
  [Nonempty (Slots K m b)] [Nonempty C] [Nonempty Z]
  {s : Schedule K E} {G : Machine K E C Z Q X m b}
  {A B ρ l D : ℝ} {S : C → Pair Q → Finset (Fin m)}

structure TestsBound (s : Schedule K E) (S : C → Pair Q → Finset (Fin m))
    (b : ℕ) (A B ρ l D : ℝ) : Prop where
  hm : 0 < m
  hb : (b:ℝ) = m*B
  good : s.Balanced B A
  hp : 0 < ρ
  hp' : ρ < 1
  test : ErrorTest ρ A l D
  law : ∀ q : Pair Q, q.1 ≠ q.2 → BinLaw m ρ (fun c => (S c q).card)

omit [Fintype Q] [Nonempty Z] in
theorem risk_cell (aG : Action s G) (h : TestsBound s S b A B ρ l D)
    (q : Pair Q) (e : Pair (Word K E m b)) :
    (𝔼 c, 𝔼 t, 𝔼 a, sliceMass (waste s G l S c t a e) q) ≤
      (Fintype.card X:ℝ) *
      ((if q.1=q.2 then (if e=(0,0) then 0 else 1) else 0)
        + risk m (Fintype.card (Slots K m b)) (Fintype.card E) D) := by
  let P := prefactor (Fintype.card (Slots K m b)) (Fintype.card E)
  let L (c : C) := if q.1=q.2 then (if e=(0,0) then (0:ℝ) else 1)
      else P^2*tail m A l (S c q).card
  have step (c : C) : (𝔼 t, 𝔼 a, sliceMass (waste s G l S c t a e) q) ≤
      (Fintype.card X:ℝ) * L c := by
    have w := expect_le_expect (s:=univ) (fun t _ => avg_waste aG l S c q t e)
    refine w.trans ?_
    rw [← mul_expect]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    by_cases k : q.1=q.2
    · simp [k,L]
    · simp only [if_neg k,L]
      rw [avg_pair]
      exact s.pair h.test.1 h.good h.hm _ h.hb _ _ _
  refine (expect_le_expect (s:=univ) (fun c _ => step c)).trans ?_
  rw [← mul_expect]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  by_cases k : q.1=q.2
  · simp only [L,if_pos k,Fintype.expect_const]
    exact le_add_of_nonneg_right (risk_pos _ _ _ _).le
  · simp only [L,if_neg k,zero_add,← mul_expect]
    exact mul_le_mul_of_nonneg_left
      ((h.law q k).discarded h.hm h.hp h.hp' h.test) (sq_nonneg _)

omit [Nonempty Z] in
theorem risk_word (aG : Action s G) (h : TestsBound s S b A B ρ l D)
    (e : Pair (Word K E m b)) :
    (𝔼 c, 𝔼 t, 𝔼 a, mass (waste s G l S c t a e)) ≤
      mass (wire Q X) * ((if e=(0,0) then (0:ℝ) else 1) +
        Fintype.card Q * risk m (Fintype.card (Slots K m b)) (Fintype.card E) D) := by
  simp only [splitMass,expect_sum_comm]
  apply (sum_le_sum (s:=univ) (fun q _ => risk_cell aG h q e)).trans
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,
    Nat.cast_mul,← splitMass,wire_mass]
  have e1 (v : ℝ) : (∑ q : Pair Q, if q.1=q.2 then v else 0) =
      (Fintype.card Q:ℝ)*v := by rw [Fintype.sum_prod_type]; simp
  rw [e1]
  exact le_of_eq (by ring)

variable [Nonempty J]

omit [Nonempty Z] in
theorem risk_total (aG : Action s G) (h : TestsBound s S b A B ρ l D)
    (T : Phases (Word K E m b) J 0) (y : Word K E m b → ℂ) (hy : y 0 = 1) :
    (𝔼 j : Record K C Z J m b, distanceSq (wire Q X) (side G T y j - remove s G T y l S j)) ≤
      mass (wire Q X) * (mass y^2-1 + mass y^2 *
        (Fintype.card Q * risk m (Fintype.card (Slots K m b)) (Fintype.card E) D)) := by
  let R := (Fintype.card Q:ℝ) * risk m (Fintype.card (Slots K m b)) (Fintype.card E) D
  let z (e : Pair (Word K E m b)) := ‖pairW y e‖^2
  let d (j : Record K C Z J m b) :=
    distanceSq (wire Q X) (side G T y j - remove s G T y l S j)
  have eq (c : C) (t : Tests K m b) (a : Pair Z) :
      (𝔼 j, d (c,t,a,j)) = ∑ e, z e*mass (waste s G l S c t a e) :=
    mean_subtraction T y _ _ hy (ideal_run aG c t a) (rule s l (S c) t)
  have avg : (𝔼 j, d j) = 𝔼 c, 𝔼 t, 𝔼 a, 𝔼 j, d (c,t,a,j) := by
    rw [avg_pair]
    apply expect_congr rfl
    intro c _
    rw [avg_pair]
    apply expect_congr rfl
    intro t _
    rw [avg_pair]
  change (𝔼 j, d j) ≤ _
  rw [avg]
  simp only [eq,expect_sum_comm,← mul_expect]
  refine (sum_le_sum (s:=univ) (fun e _ => mul_le_mul_of_nonneg_left (risk_word aG h e)
    (show 0 ≤ z e from sq_nonneg _))).trans ?_
  have step (e) : z e * (mass (wire Q X)*((if e=(0,0) then (0:ℝ) else 1)+R)) =
      mass (wire Q X)*(z e*(1+R)-(if e=(0,0) then 1 else 0)) := by
    by_cases h0 : e=(0,0)
    · simp [h0,z,pairW,hy]
    · simp [h0]
      ring
  change (∑ e, z e*(mass (wire Q X)*((if e=(0,0) then 0 else 1)+R))) ≤ _
  simp only [step,← mul_sum,sum_sub_distrib,← sum_mul,sum_ite_eq',mem_univ,if_true]
  rw [show (∑ e, z e) = mass y ^ 2 from pairs_mass y]
  exact le_of_eq (by dsimp [R]; ring)

end
end Planar
#print axioms Planar.risk_total

