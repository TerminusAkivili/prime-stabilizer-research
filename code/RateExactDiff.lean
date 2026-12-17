import RateLogs
open Real
namespace Planar.Bounds
noncomputable section

theorem boundExactDiff {Ω : Type} [Nonempty Ω] (S : Ω → Spectrum)
    {n p : ℕ} [Fact p.Prime] (graph : Graphs S p) (odd : (2:ZMod p) ≠ 0) :
    ExactCubic p n (1/(10*p)*log 2) := by
  have ht : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (by
    intro h
    subst p
    exact odd (by simpa using (CharP.cast_eq_zero (ZMod 2) 2)))
  have hp : (3:ℝ) ≤ p := by exact_mod_cast ht
  have h0 : (0:ℝ) < p := by linarith
  have hr : 0 < 2/(p:ℝ) := by positivity
  have hr' : 2/(p:ℝ) < 1 := (div_lt_one h0).mpr (by linarith)
  let x := arc (1/3) (by norm_num) (by norm_num)
  have hl := down3.trans (log_le_log (by norm_num) hp)
  have hc : 156/1000 ≤ shearSaving x (log p) := by
    apply saving hl
    norm_num [Corner.wid,x,arc]
  have hb : exp (-shearSaving x (log p)) ≤ 858/1000 :=
    decreasing hc (reciprocal (by norm_num)
      (certificate 1000000000036321580410003 1168826203086553274690099
        (by norm_num [scale]) (by decide +kernel) (by norm_num [scale])))
  let ρ := 2/(p:ℝ)
  have hd : 284/1000/p ≤ decay ρ (shearSaving x (log p)) := by
    let t := exp (-shearSaving x (log p))
    have hp' : 0 < ρ*t+(1-ρ) := add_pos (mul_pos hr (exp_pos _)) (sub_pos.mpr hr')
    rw [decay]
    have e : (284:ℝ)/1000/p=ρ*(1-858/1000) := by unfold ρ; ring
    rw [e]
    change ρ * _ ≤ -log (ρ*t+(1-ρ))
    have h : t ≤ 858/1000 := hb
    have h' : 0 < ρ := hr
    nlinarith [log_le_sub_one_of_pos hp',mul_le_mul_of_nonneg_left h h'.le]
  have t : ExactShear p x x x (28/100/p) (1/(10*p)*log 2) := by
    refine ⟨hr,hr',?_⟩
    apply bounds (M:=0) (log_pos (by linarith)) (by positivity) (by norm_num) hd
    · exact Or.inr ⟨rfl,rfl⟩
    · simp only [marginA,Corner.place,Corner.same,mul_zero,sub_zero]
      norm_num [x,arc]
      field_simp
      linarith [up2]
    · simp only [marginB,Corner.place,Corner.same,mul_zero,sub_zero]
      exact mul_pos x.width_pos (by
        rw [one_mul]
        exact sub_pos.mpr (div_lt_div_of_pos_right (by norm_num) h0))
  exact exact_shear S graph odd t le_rfl
end
end Planar.Bounds
#print axioms Planar.Bounds.boundExactDiff
