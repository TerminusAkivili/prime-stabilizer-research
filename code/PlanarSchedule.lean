import PlanarShuffle
import PlanarTail
import Tilt
open Finset Real
open scoped BigOperators
namespace Planar
noncomputable section

abbrev Slots (K : Type) (m b : ℕ) := (Fin m × K) ⊕ Fin b
abbrev Word (K E : Type) (m b : ℕ) := Slots K m b → E
abbrev Assignment (K : Type) (m b : ℕ) := Equiv.Perm (Slots K m b)

structure Schedule (K E : Type) where
  keep : E → Bool
  mark : K → E → Bool
  rate : K → E → ℝ
  nonneg : ∀ k e, 0 ≤ rate k e
  le_one : ∀ k e, rate k e ≤ 1

namespace Schedule
variable {K E : Type} [Fintype K] {m b : ℕ} (s : Schedule K E)

def accept (e : E) : ℝ := if s.keep e then 1 else 0
def acceptAll (w : Word K E m b) := ∏ j : Fin b, s.accept (w (.inr j))
def rates (w : Word K E m b) :=
  ∏ i : Fin m, ∏ k : K, s.rate k (w (.inl (i,k)))

def count (S : Finset (Fin m)) (w : Word K E m b) :=
  ∑ i : Fin m, ∑ k : K, if i ∈ S ∧ s.mark k (w (.inl (i,k))) then 1 else 0

def value (w : Word K E m b) := s.rates w * s.acceptAll w

def pay (S : Finset (Fin m)) (t : ℝ) (w : Word K E m b) :=
  s.value w * t^s.count S w

def Balanced (B A : ℝ) : Prop := ∀ e,
    (∑ k, s.rate k e * (if s.mark k e then 1+A else 1)) + B*s.accept e ≤
      (Fintype.card K:ℝ) + B

omit [Fintype K] in
theorem acc_range (w : Word K E m b) : s.acceptAll w = 0 ∨ s.acceptAll w = 1 := by
  by_cases h : ∀ j : Fin b, s.keep (w (.inr j)) = true
  · right; simp [acceptAll,accept,h]
  · push Not at h
    obtain ⟨j,hj⟩ := h
    exact Or.inl (prod_eq_zero (mem_univ j) (show s.accept _ = 0 by simp [accept,hj]))

theorem value_range (w : Word K E m b) : 0 ≤ s.value w ∧ s.value w ≤ 1 := by
  have hp : 0 ≤ s.rates w := prod_nonneg fun i _ => prod_nonneg fun k _ => s.nonneg _ _
  have hi : s.rates w ≤ 1 := prod_le_one (fun i _ =>
    prod_nonneg fun k _ => s.nonneg _ _) (fun i _ =>
      prod_le_one (fun k _ => s.nonneg _ _) (fun k _ => s.le_one _ _))
  unfold value
  rcases s.acc_range w with h|h <;> simp [h,hp,hi]

def single (S : Finset (Fin m)) (t : ℝ) (i : Slots K m b) (e : E) : ℝ :=
  match i with
  | .inl (u,k) => s.rate k e * (if u ∈ S ∧ s.mark k e then t else 1)
  | .inr _ => s.accept e

theorem product (S : Finset (Fin m)) (t : ℝ) (w : Word K E m b) :
    s.pay S t w = ∏ i, s.single S t i (w i) := by
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  have step (u : Fin m) (k : K) :
      s.single S t (.inl (u,k) : Slots K m b) (w (.inl (u,k))) =
      s.rate k (w (.inl (u,k))) *
        t^(if u ∈ S ∧ s.mark k (w (.inl (u,k))) then 1 else 0 : ℕ) := by
    unfold single
    split <;> simp_all
  simp only [pay,value,rates,acceptAll,count,step,prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum]
  unfold single
  ring

def tau (A : ℝ) (S : Finset (Fin m)) := tiltBase A ((S.card:ℝ)/m)

theorem tau_ge_one {A : ℝ} (ha : 0 ≤ A) (S : Finset (Fin m)) : 1 ≤ tau A S :=
  le_add_of_nonneg_right (by positivity)

theorem tau_sum {A : ℝ} (ha : 0 ≤ A) (S : Finset (Fin m)) :
    (∑ i : Fin m, if i ∈ S then tau A S else 1) ≤ m*(1+A) := by
  have e (i : Fin m) : (if i ∈ S then tau A S else 1) =
      1 + (if i ∈ S then tau A S - 1 else 0) := by split <;> ring
  simp only [e,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,← sum_filter,filter_mem_eq_inter,univ_inter]
  rcases eq_zero_or_pos S.card with h|h
  · simp only [h,Nat.cast_zero,zero_mul,add_zero]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) ha]
  have hm : 0 < m := h.trans_le (by simpa using card_le_univ S)
  unfold tau tiltBase
  apply le_of_eq
  field_simp
  ring

omit [Fintype K] in
theorem single_nonneg (S : Finset (Fin m)) {t : ℝ} (ht : 0 ≤ t)
    (i : Slots K m b) (e : E) : 0 ≤ s.single S t i e := by
  rcases i with ⟨u,k⟩|j
  · exact mul_nonneg (s.nonneg k e) (by split <;> simp [ht])
  · simp [single,accept]
    split <;> simp

theorem single_bound {A B : ℝ} (ha : 0 ≤ A) (h : s.Balanced B A)
    (S : Finset (Fin m)) (hb : (b:ℝ) = m*B) (e : E) :
    (∑ i : Slots K m b, s.single S (tau A S) i e) ≤ (Fintype.card (Slots K m b):ℝ) := by
  have step (k : K) (_ : k ∈ univ) :
      (∑ i : Fin m, s.single S (tau A S) (.inl (i,k) : Slots K m b) e) ≤
      m*(s.rate k e*(if s.mark k e then 1+A else 1)) := by
    by_cases hk : s.mark k e = true
    · simp only [single,hk,and_true,if_true,← mul_sum]
      rw [mul_left_comm (m:ℝ)]
      exact mul_le_mul_of_nonneg_left (tau_sum ha S) (s.nonneg _ _)
    · simp [single,hk]
  have ge := sum_le_sum step
  rw [← mul_sum] at ge
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,sum_comm]
  have rest : (∑ i : Fin b, s.single S (tau A S) (.inr i : Slots K m b) e) =
      m*B*s.accept e := by simp [single,hb]
  rw [rest,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_add,Nat.cast_mul,hb]
  linarith [mul_le_mul_of_nonneg_left (h e) (Nat.cast_nonneg (α:=ℝ) m)]

theorem mean [Fintype E] [DecidableEq K] [DecidableEq E] [Nonempty (Slots K m b)]
    {A B : ℝ} (ha : 0 ≤ A) (h : s.Balanced B A)
    (S : Finset (Fin m)) (hb : (b:ℝ) = m*B) (w : Word K E m b) :
    (𝔼 σ : Assignment K m b, s.pay S (tau A S) (w ∘ σ)) ≤
      prefactor (Fintype.card (Slots K m b)) (Fintype.card E) := by
  simp only [product,Function.comp_apply]
  exact shuffle w (s.single S (tau A S))
    (s.single_nonneg S (zero_le_one.trans (tau_ge_one ha S))) (s.single_bound ha h S hb)

end Schedule
end
end Planar
#print axioms Planar.Schedule.mean

