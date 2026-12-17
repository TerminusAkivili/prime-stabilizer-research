import PlanarSchedule
open Finset Real
open scoped BigOperators
namespace Planar
noncomputable section
namespace Schedule
variable {K E : Type} [Fintype K] {m b : ℕ} (s : Schedule K E)

def trim (threshold : ℝ) (S : Finset (Fin m)) (w v : Word K E m b) :=
  (↑(s.count S w + s.count S v):ℝ) ≤ threshold*S.card

def omitted (threshold : ℝ) (S : Finset (Fin m)) (w v : Word K E m b) : ℝ :=
  open scoped Classical in if s.trim threshold S w v then 0 else s.value w * s.value v

def scars (S : Finset (Fin m)) (w : Word K E m b) := by
  classical
  exact S.filter (fun i => ∃ k : K, s.mark k (w (.inl (i,k))) = true)

theorem scars_le (S : Finset (Fin m)) (w : Word K E m b) :
    (s.scars S w).card ≤ s.count S w := by
  classical
  unfold scars count
  rw [← univ_inter S,← filter_mem_eq_inter,filter_filter,card_filter]
  simp only [filter_mem_eq_inter,univ_inter]
  refine sum_le_sum ?_
  intro i _
  split
  · rename_i h
    obtain ⟨hi,k,hk⟩ := h
    apply le_trans _ (single_le_sum (f:=fun q =>
      if i ∈ S ∧ s.mark q (w (.inl (i,q))) then 1 else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ k))
    simp [hi,hk]
  · exact Nat.zero_le _

theorem covered {l : ℝ} {S : Finset (Fin m)} {w v : Word K E m b}
    (ok : s.trim l S w v) :
    s.scars S w ∪ s.scars S v ⊆ S ∧
    ((s.scars S w ∪ s.scars S v).card:ℝ) ≤ l*S.card := by
  classical
  exact ⟨union_subset (filter_subset _ _) (filter_subset _ _),le_trans
    (Nat.cast_le.mpr ((card_union_le _ _).trans (Nat.add_le_add
      (s.scars_le S w) (s.scars_le S v)))) ok⟩

theorem markov {A : ℝ} (ha : 0 ≤ A) (hm : 0 < m) (l : ℝ)
    (S : Finset (Fin m)) (w v : Word K E m b) :
    s.omitted l S w v ≤ s.pay S (tau A S) w * s.pay S (tau A S) v *
      tail m A l S.card := by
  classical
  let t := tau A S
  have ht : 1 ≤ t := tau_ge_one ha S
  have pos : 0 < t := zero_lt_one.trans_le ht
  have val : 0 ≤ s.value w*s.value v := mul_nonneg (s.value_range w).1 (s.value_range v).1
  have ca : 0 < tail m A l S.card := exp_pos _
  rw [pay,pay,mul_mul_mul_comm,← pow_add,mul_assoc,omitted]
  change _ ≤ s.value w*s.value v * (t^(s.count S w + s.count S v) * _)
  split
  · positivity
  · rename_i no
    have over := (not_le.mp (show ¬ ((s.count S w + s.count S v : ℕ):ℝ) ≤ l*S.card from no)).le
    apply le_mul_of_one_le_right val
    rw [← exp_log pos] -- remove only the power base
    rw [← exp_nat_mul,tail,← exp_add,one_le_exp_iff]
    have eq : (m:ℝ)*penalty A l ((S.card:ℝ)/m) = l*S.card*log t := by
      change (m:ℝ)*(l*((S.card:ℝ)/m)*log t) = _
      field_simp
    rw [neg_mul,eq]
    linarith [mul_le_mul_of_nonneg_right over (log_nonneg ht)]

theorem pair [Fintype E] [DecidableEq K] [DecidableEq E] [Nonempty (Slots K m b)]
    {A B : ℝ} (ha : 0 ≤ A) (h : s.Balanced B A) (hm : 0 < m)
    (S : Finset (Fin m)) (hb : (b:ℝ) = m*B) (l : ℝ) (w v : Word K E m b) :
    (𝔼 σ : Assignment K m b, 𝔼 σ' : Assignment K m b, s.omitted l S (w ∘ σ) (v ∘ σ')) ≤
      prefactor (Fintype.card (Slots K m b)) (Fintype.card E)^2 * tail m A l S.card := by
  let f (σ : Assignment K m b) := s.pay S (tau A S) (w ∘ σ)
  let g (σ : Assignment K m b) := s.pay S (tau A S) (v ∘ σ)
  apply le_trans (b:=𝔼 σ, 𝔼 σ', f σ * g σ' * tail m A l S.card)
  · apply expect_le_expect
    intro σ _
    apply expect_le_expect
    intro σ' _
    exact s.markov ha hm l S (w ∘ σ) (v ∘ σ')
  simp only [← expect_mul,← Fintype.expect_mul_expect]
  rw [sq]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply mul_le_mul (s.mean ha h S hb w) (s.mean ha h S hb v)
  · apply expect_nonneg
    intro σ' _
    apply mul_nonneg (s.value_range (v ∘ σ')).1
    exact pow_nonneg (zero_le_one.trans (tau_ge_one ha S)) _
  · unfold prefactor; positivity

end Schedule

abbrev Label (p : ℕ) := Fin 3 → ZMod p

variable {p : ℕ} [Fact p.Prime]
def wide (e : Label p) : Bool := decide (e 1 ≠ 0 ∨ e 2 ≠ 0)
def thin (e : Label p) : Bool := decide (e 2 ≠ 0)

def one (p : ℕ) [Fact p.Prime] : Schedule Unit (Label p) where
  keep e := !(wide e)
  mark _ e := wide e
  rate _ _ := 1
  nonneg _ _ := zero_le_one
  le_one _ _ := le_rfl

def five (p : ℕ) [Fact p.Prime] : Schedule (Fin 5) (Label p) where
  keep e := !(wide e)
  mark k e := if k=4 then wide e else thin e
  rate k e := if k=1 ∧ thin e then 1/2 else 1
  nonneg _ _ := by split <;> norm_num
  le_one _ _ := by split <;> norm_num

theorem shear_balance (a : ℝ) : (one p).Balanced a a := by
  intro e
  cases h : wide e <;> simp [one,Schedule.accept,h]

/-- No independence of the three slots is required. The last-gate mark
contains the mark used at each of the preceding four gates. -/
theorem residue_balance {a : ℝ} (ha : 1/35 ≤ a) :
    (five p).Balanced (5*a) (ResidueProgram.tilt a) := by
  intro e
  have h : thin e = true → wide e = true := by simp [thin,wide]; tauto
  cases h₁ : thin e <;> cases h₂ : wide e <;>
    simp +decide [five,Schedule.accept,h₁,h₂,Fin.sum_univ_succ,ResidueProgram.tilt] at h ⊢ <;>
    first | contradiction | linarith

end
end Planar
#print axioms Planar.Schedule.pair
#print axioms Planar.residue_balance

