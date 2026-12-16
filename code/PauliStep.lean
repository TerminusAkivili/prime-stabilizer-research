import SelfDual
open Chirp PrimeFourier Finset ComplexConjugate
namespace PauliMoment
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {V J : Type} [AddCommGroup V] [Fintype V] [Fintype J]

/-- Shifted rows are padded by zero for noncommuting indices. The incidence
    inequality counts for each label how many tests commute with it. -/
theorem diagonal_sum (b w : V → ℝ) (shift : (ZMod p) → J → V) (m : J → V → ℝ)
    (f : (J × V) → (ZMod p) → ℂ)
    (data : ∀ i u t, ‖f (i,u) t‖^2 = m i (u+shift t i) * b (u+shift t i))
    (inc : ∀ u, (p:ℝ)*(∑ i, (m i u)^2) ≤ Fintype.card J +
      (p:ℝ)*Fintype.card J*w u)
    (hb : ∀ u, 0 ≤ b u ∧ b u ≤ 1) (hw : ∀ u, 0 ≤ w u) :
    (∑ z, ∑ t, (‖f z t‖^2)^2) ≤ Fintype.card J *
      ((∑ u, (b u)^2) + p * ∑ u, w u*b u) := by
  have e (t : (ZMod p)) : (∑ z, (‖f z t‖^2)^2) =
      ∑ u, (∑ i, (m i u)^2) * (b u)^2 := by
    rw [Fintype.sum_prod_type]
    simp only [sum_mul]
    rw [sum_comm (f:=fun u i => (m i u)^2 * b u^2)]
    apply sum_congr rfl
    intro i _
    apply Fintype.sum_equiv (Equiv.addRight (shift t i))
    intro u
    rw [data,mul_pow]
    rfl
  rw [sum_comm]
  simp only [e,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum (fun u _ => ?_)
  have h1 := mul_le_mul_of_nonneg_right (inc u) (sq_nonneg (b u))
  have h2 := mul_le_mul_of_nonneg_left (show b u^2 ≤ b u by nlinarith [(hb u).1,(hb u).2])
    (show 0 ≤ (p:ℝ)*Fintype.card J*w u by have := hw u; positivity)
  linarith

omit [Fact p.Prime] in
theorem pair_sum (b : V → ℝ) (shift : (ZMod p) → J → V) (j : J → V)
    (m : J → V → ℝ) (f : (J × V) → (ZMod p) → ℂ)
    (data : ∀ i u t, ‖f (i,u) t‖^2 = m i (u+shift t i) * b (u+shift t i))
    (mle : ∀ i u, m i u ≤ 1) (hb : ∀ u, 0 ≤ b u)
    (law : ∀ t h i, shift (t+h) i = shift t i + shift h i)
    (perm : ∀ h, h ≠ 0 → ∃ σ : J ≃ J, ∀ i, shift h i = j (σ i))
    (t h : (ZMod p)) (hh : h ≠ 0) :
    (∑ z, ‖f z t‖^2 * ‖f z (t+h)‖^2) ≤ ∑ i, ∑ u, b u * b (u+j i) := by
  obtain ⟨σ,e⟩ := perm h hh
  have le (i : J) (u : V) (s : (ZMod p)) : ‖f (i,u) s‖^2 ≤ b (u+shift s i) := by
    rw [data]
    exact mul_le_of_le_one_left (hb _) (mle i _)
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun u _ =>
    mul_le_mul (le i u t) (le i u (t+h)) (sq_nonneg _) (hb _)))).trans_eq ?_
  apply Fintype.sum_equiv σ
  intro i
  apply Fintype.sum_equiv (Equiv.addRight (shift t i))
  intro u
  simp only [Equiv.coe_addRight,law,e,add_assoc]

theorem step_fourth [Nonempty J] (D : ℝ) (hd : 0 < D)
    (b w : V → ℝ) (χ : V → V → ℂ)
    (char : ∀ v x y, χ v (x+y) = χ v x * χ v y)
    (dual : ∀ v, ∑ u, χ v u * (b u : ℂ) = D * (b v : ℂ))
    (skew : ∀ u v, χ u v = conj (χ v u))
    (j : J → V)
    (cut : ∀ v, 1 + ∑ i, χ v (j i) = (Fintype.card J + 1:ℂ)*w v)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ 1) (hw : ∀ v, 0 ≤ w v)
    (shift : (ZMod p) → J → V) (m : J → V → ℝ) (f : (J × V) → (ZMod p) → ℂ)
    (law : ∀ t h i, shift (t+h) i = shift t i + shift h i)
    (perm : ∀ h, h ≠ 0 → ∃ σ : J ≃ J, ∀ i, shift h i = j (σ i))
    (mle : ∀ i u, m i u ≤ 1)
    (inc : ∀ u, (p:ℝ)*(∑ i, (m i u)^2) ≤ Fintype.card J +
      (p:ℝ)*Fintype.card J*w u)
    (data : ∀ i u t, ‖f (i,u) t‖^2 = m i (u+shift t i) * b (u+shift t i)) :
    ∑ z, ∑ s, (‖four ZMod.stdAddChar (f z) s‖^2)^2 ≤
      p * Fintype.card J * ((∑ v, b v^2) + (p+2*(p:ℝ)^3)*(∑ v, w v*b v)) := by
  have e := averaged f _ _ (diagonal_sum b w shift m f data inc hb hw)
    (fun t h hh => (pair_sum b shift j m f data mle (fun u => (hb u).1) law perm t h hh).trans
      (subgroup_pair D hd b χ char dual skew j w cut hb hw))
  refine e.trans ?_
  have a : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α:=J)
  have e1 : ((p:ℝ)+1)*(p-1)*p*((Fintype.card J:ℝ)+1) ≤
      Fintype.card J * (2*(p:ℝ)^3) := by
    have h := mul_le_mul_of_nonneg_right a (show 0 ≤ (p:ℝ)^3 by positivity)
    nlinarith [show 0 ≤ (p:ℝ)*(Fintype.card J:ℝ) by positivity]
  have pos := sum_nonneg (s:=univ) (fun v _ => mul_nonneg (hw v) (hb v).1)
  rw [mul_assoc (p:ℝ) (Fintype.card J:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith [mul_le_mul_of_nonneg_right e1 pos]

end
end PauliMoment
#print axioms PauliMoment.step_fourth

