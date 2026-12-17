import PlanarCover

open Finset Real
namespace Planar
noncomputable section
variable {ι : Type} [DecidableEq ι]

def bern (q : ℝ) (S T : Finset ι) := q^T.card*(1-q)^(S \ T).card
def maskPrice (c : ℝ) (S T : Finset ι) := exp (-c*(S \ T).card)

theorem containment (S D : Finset ι) (hD : D ⊆ S) (q : ℝ) :
    (∑ T ∈ S.powerset with D ⊆ T, bern q S T) = q^D.card := by
  let g (i : ι) := if i ∈ D then (0:ℝ) else 1-q
  have step (T : Finset ι) : (if D ⊆ T then bern q S T else 0) =
      (∏ _ ∈ T, q)*∏ i ∈ S \ T, g i := by
    by_cases h : D ⊆ T
    · have e (i) (hi : i ∈ S \ T) : g i = 1-q :=
        if_neg (fun hi' => (mem_sdiff.mp hi).2 (h hi'))
      rw [if_pos h,prod_congr rfl e]
      simp [bern]
    · obtain ⟨i,hi,ht⟩ := not_subset.mp h
      rw [if_neg h,prod_eq_zero (mem_sdiff.mpr ⟨hD hi,ht⟩) (show g i = 0 from if_pos hi),mul_zero]
  rw [sum_filter]
  simp only [step]
  rw [← prod_add (fun _ => q) g S]
  have eq (i : ι) : q+g i = if i ∈ D then q else 1 := by
    by_cases h : i ∈ D <;> simp [g,h]
  simp only [eq]
  rw [prod_ite_mem S D (fun _ => q),inter_eq_right.mpr hD,prod_const]

theorem mask_cost (S : Finset ι) (q c : ℝ) :
    (∑ T ∈ S.powerset, bern q S T * maskPrice c S T) =
    (q+(1-q)*exp (-c))^S.card := by
  rw [← prod_const (s:=S),prod_add (fun _ => q) (fun _ => (1-q)*exp (-c)) S]
  refine sum_congr rfl ?_
  intro T _
  rw [prod_const,prod_const,bern,maskPrice,mul_pow,← exp_nat_mul,mul_comm (-c),mul_assoc]

def CoverTest (s c d : ℝ) : Prop :=
  (s = 0 ∧ d ≤ c) ∨ ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    log (q+(1-q)*exp (-c)) - s*log q ≤ -d

/-- A single cover for every support, with actual weighted prices, no
rounding of s times the number of useful sites, and overhead m+1. -/
theorem mask_cover {s c d : ℝ} (ok : CoverTest s c d) (S : Finset ι)
    {m : ℕ} (hm : S.card ≤ m) :
    ∃ C : Finset (Finset ι), C ⊆ S.powerset ∧
       (∀ D ⊆ S, (D.card:ℝ) ≤ s*S.card → ∃ T ∈ C, D ⊆ T) ∧
       (∑ T ∈ C, maskPrice c S T) ≤ ((m:ℝ)+1)*exp (-d*S.card) := by
  have mp : (S.card:ℝ) ≤ m := by exact_mod_cast hm
  rcases ok with ⟨rfl,h⟩ | ⟨q,hq,hq',hs⟩
  · refine ⟨{∅},by simp,?_,?_⟩
    · intro D _ hz
      simp at hz
      simp [hz]
    · rw [sum_singleton,maskPrice,sdiff_empty]
      exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h)
        (Nat.cast_nonneg _))).trans (le_mul_of_one_le_left (exp_pos _).le (by simp))
  let U := S.powerset.filter (fun D => (D.card:ℝ) ≤ s*S.card)
  have nq := sub_pos.mpr hq'
  have hμ (T : Finset ι) (_ : T ∈ S.powerset) : 0 < bern q S T := by
    unfold bern
    positivity
  have hp (T : Finset ι) (_ : T ∈ S.powerset) : 0 < maskPrice c S T := exp_pos _
  have ne : S.powerset.Nonempty := ⟨∅,by simp⟩
  have key (D : Finset ι) (hD : D ∈ U) :
      (∑ T ∈ S.powerset, bern q S T * maskPrice c S T) ≤
      exp (-d*S.card)*(∑ T ∈ S.powerset with D ⊆ T, bern q S T) := by
    have ⟨hsD,hd⟩ := mem_filter.mp hD
    rw [mask_cost,containment S D (mem_powerset.mp hsD),← log_le_log_iff
      (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity),log_exp,log_pow]
    linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) S.card),
      mul_le_mul_of_nonpos_right hd (log_nonpos hq.le hq'.le)]
  obtain ⟨C,sub,hc,b⟩ := greedy (fun D T : Finset ι => D ⊆ T)
    U S.powerset _ _ _ (exp_pos _) hμ hp ne key
  refine ⟨C,sub,fun D subD hd => hc D (mem_filter.mpr ⟨mem_powerset.mpr subD,hd⟩),b.trans ?_⟩
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have le : log U.card ≤ (S.card:ℝ) := by
    by_cases hz : U.card = 0
    · simp [hz]
    have raw : U.card ≤ 2^S.card :=
      (card_le_card (filter_subset _ _)).trans_eq (card_powerset S)
    have bound : (U.card:ℝ) ≤ (2:ℝ)^S.card := by exact_mod_cast raw
    have cp : 0 < (U.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    refine (Real.log_le_log cp bound).trans ?_
    rw [log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  linarith
end
end Planar
#print axioms Planar.mask_cover

