import PlanarScale

/- Weighted deterministic covering. A mask is allowed to have any size.
We pay its actual price. This avoids four integer roundings in the
fixed-size probabilistic argument. -/
open Real Finset
namespace Planar
noncomputable section

private theorem fraction_log {u n : ℝ} (hu : 0 < u) (hn : 0 < n) :
    (n-u)/n ≤ log n - log u := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hn)
  rw [Real.log_div hu.ne' hn.ne'] at h
  rw [sub_div,div_self hn.ne']
  linarith

section Greedy
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable (R : α → β → Prop) [DecidableRel R]

omit [DecidableEq α] [DecidableEq β] in
private theorem cheap (A : Finset α) (B : Finset β) (price μ : β → ℝ)
    (H : ℝ) (hμ : ∀ b ∈ B, 0 < μ b)
    (hit : ∀ a ∈ A, (∑ b ∈ B, μ b*price b) ≤ H*(∑ b ∈ B with R a b, μ b))
    (hb : B.Nonempty) :
    ∃ b ∈ B, (A.card:ℝ)*price b ≤ H*(A.filter (fun a => R a b)).card := by
  have sum := sum_le_sum hit
  simp only [sum_const,nsmul_eq_mul,← Finset.mul_sum,sum_filter] at sum
  rw [sum_comm (s:=A)] at sum
  have cmp : (∑ b ∈ B, μ b*((A.card:ℝ)*price b)) ≤
      ∑ b ∈ B, μ b*(H*(A.filter (fun a => R a b)).card) := by
    simp only [Finset.mul_sum] at sum
    apply le_trans (le_of_eq _) (le_trans sum (le_of_eq _))
    · exact sum_congr rfl (fun b _ => by ring)
    · refine sum_congr rfl ?_
      intro b _
      rw [← Finset.mul_sum,← sum_filter,sum_const,nsmul_eq_mul]
      ring
  obtain ⟨b,bB,h⟩ := exists_le_of_sum_le hb cmp
  exact ⟨b,bB,(mul_le_mul_iff_right₀ (hμ b bB)).mp h⟩

theorem greedy (A : Finset α) (B : Finset β) (price μ : β → ℝ)
    (H : ℝ) (hH : 0 < H) (hμ : ∀ b ∈ B, 0 < μ b)
    (hp : ∀ b ∈ B, 0 < price b) (hb : B.Nonempty)
    (hit : ∀ a ∈ A, (∑ b ∈ B, μ b*price b) ≤ H*(∑ b ∈ B with R a b, μ b)) :
    ∃ C : Finset β, C ⊆ B ∧ (∀ a ∈ A, ∃ b ∈ C, R a b) ∧
      (∑ b ∈ C, price b) ≤ H*(1+log A.card) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|ne
    · exact ⟨∅,empty_subset _,by simp,by simp [hH.le]⟩
    obtain ⟨b,hbB,hb'⟩ := cheap R A B price μ H hμ hit hb
    let T := A.filter (fun a => R a b)
    have hn : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ne
    have hT : T.Nonempty := by
      by_contra h
      have z : T.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
      change _ ≤ H*(T.card:ℝ) at hb'
      rw [z,Nat.cast_zero,mul_zero] at hb'
      exact (mul_pos hn (hp b hbB)).not_ge hb'
    let U := A \ T
    have sU : U ⊂ A := sdiff_ssubset (filter_subset _ _) hT
    have nt : (U.card:ℝ) + T.card = A.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (filter_subset (fun a => R a b) A)
    have pr : price b ≤ H * (((A.card:ℝ)-U.card)/A.card) := by
      rw [← mul_div_assoc,le_div_iff₀ hn,show (A.card:ℝ)-U.card=T.card by linarith,mul_comm]
      exact hb'
    rcases U.eq_empty_or_nonempty with z|nu
    · refine ⟨{b},singleton_subset_iff.mpr hbB,?_,?_⟩
      · intro a ha
        exact ⟨b,mem_singleton_self _,by
          by_contra h
          have : a ∈ U := mem_sdiff.mpr ⟨ha,fun ha' => h (mem_filter.mp ha').2⟩
          simp [z] at this⟩
      · rw [z,card_empty,Nat.cast_zero,sub_zero,div_self hn.ne',mul_one] at pr
        rw [sum_singleton]
        exact pr.trans (le_mul_of_one_le_right hH.le
          (le_add_of_nonneg_right (log_natCast_nonneg _)))
    · obtain ⟨C,hC,cov,bnd⟩ := ih U sU (fun a ha => hit a (sU.1 ha))
      refine ⟨insert b C,insert_subset hbB hC,?_,?_⟩
      · intro a ha
        by_cases h : R a b
        · exact ⟨b,mem_insert_self _ _,h⟩
        · obtain ⟨j,hj,k⟩ := cov a (mem_sdiff.mpr ⟨ha,fun h' => h (mem_filter.mp h').2⟩)
          exact ⟨j,mem_insert_of_mem hj,k⟩
      · have hi : (∑ j ∈ insert b C, price j) ≤ price b + ∑ j ∈ C, price j := by
          by_cases h : b ∈ C
          · rw [insert_eq_of_mem h]
            exact le_add_of_nonneg_left (hp b hbB).le
          · exact (sum_insert h).le
        have hu : 0 < (U.card:ℝ) := by exact_mod_cast card_pos.mpr nu
        linarith [mul_le_mul_of_nonneg_left (fraction_log hu hn) hH.le]

end Greedy
end
end Planar
#print axioms Planar.greedy

