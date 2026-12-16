import OneQudit
open PrimeFourier Chirp Finset ComplexConjugate

namespace AffinePhase
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem root_mode (g : (ZMod p) → ℂ) (d : (ZMod p)) (hd : d ≠ 0) (c : ℂ)
    (h : ∀ t, g (t+d) = c*g t) :
    ∃ b : (ZMod p), ∀ t, g t = g 0 * ZMod.stdAddChar (b*t) := by
  let χ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  by_cases cl : ∀ t, g t = g 0
  · exact ⟨0, fun t => by simpa using cl t⟩
  obtain ⟨k,_,hk⟩ := nonconstant_mode χ (ZMod.isPrimitive_stdAddChar p) g cl
  have e := translate χ g d k
  rw [show (fun y => g (y+d)) = fun y => c*g y from funext h, scaled] at e
  have he := mul_right_cancel₀ hk e
  refine ⟨-k,fun t => ?_⟩
  refine PrimeFourier.iterate d hd (fun x => g x = g 0*χ (-k*x)) (by simp) ?_ t
  intro x ih
  rw [h,ih,he,mul_add,AddChar.map_add_eq_mul,neg_mul k d,mul_comm k d]
  ring

theorem on_line (odd : (2:(ZMod p)) ≠ 0) (f : (ZMod p) → ℂ) (h0 : f 0 ≠ 0)
    (h1 : f 1 ≠ 0) (hn : ¬Magic ZMod.stdAddChar f) :
    ∃ a b : (ZMod p), ∀ t, f t = f 0 * ZMod.stdAddChar (a*t^2+b*t) := by
  let χ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  have nz : f ≠ 0 := fun e => h0 (congrFun e 0)
  have bad := mt (fun h => And.intro nz h : _ → Magic ZMod.stdAddChar f) hn
  push Not at bad
  obtain ⟨d,k,hdk,c,he⟩ := bad
  have hd : d ≠ 0 := by
    rintro rfl
    have ec : c = 1 := by
      have v := he 0
      simp at v
      exact mul_right_cancel₀ h0 (v.symm.trans (one_mul _).symm)
    have r := he 1
    simp [ec] at r
    have v : χ k = 1 := mul_right_cancel₀ h1 (r.symm.trans (one_mul _).symm)
    exact hdk (Prod.ext rfl (ZMod.injective_stdAddChar (v.trans (χ.map_zero_eq_one).symm)))
  let a : (ZMod p) := k/(2*d)
  have ak : a*(2*d) = k := div_mul_cancel₀ _ (mul_ne_zero odd hd)
  let g (t : (ZMod p)) := χ (-(a*t^2))*f t
  have s (t : (ZMod p)) : g (t+d) = (c*χ (-(a*d^2))) * g t := by
    dsimp [g]
    rw [he]
    have e : χ (-(a*(t+d)^2)) * χ (t*k) = χ (-(a*d^2))*χ (-(a*t^2)) := by
      rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
      congr 1
      linear_combination -t*ak
    change χ _ * (c * χ _ * f t) = _
    linear_combination (c * f t)*e
  obtain ⟨b,hb⟩ := root_mode g d hd _ s
  refine ⟨a,b,fun t => ?_⟩
  have r := hb t
  change χ _ * f t = χ _ * f 0 * χ _ at r
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),neg_zero,
    AddChar.map_zero_eq_one,one_mul] at r
  apply mul_left_cancel₀ (char_ne χ (-(a*t^2)))
  rw [r,mul_left_comm (χ _) (f 0)]
  change _ = f 0 * (χ _ * χ _)
  rw [← AddChar.map_add_eq_mul,neg_add_cancel_left]


theorem gauss (odd : (2:(ZMod p)) ≠ 0) (a b : (ZMod p)) (ha : a ≠ 0) :
    ‖∑ t, ZMod.stdAddChar (a*t^2+b*t)‖^2 = (p:ℝ) := by
  let χ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  let g (t : (ZMod p)) := χ (a*t^2+b*t)
  have off (h : (ZMod p)) (hh : h ≠ 0) : corr g h = 0 := by
    have e (t : (ZMod p)) : conj (g t) * g (t+h) =
        χ (a*h^2+b*h)*χ (t*(2*a*h)) := by
      dsimp [g]
      rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [corr,e,← Finset.mul_sum,
      cancel χ (ZMod.isPrimitive_stdAddChar p) _ (mul_ne_zero (mul_ne_zero odd ha) hh),mul_zero]
  have hit : four χ (corr g) 0 = (p:ℂ) := by
    rw [four,sum_eq_single 0]
    · simp [corr_zero,size,g,ZMod.card]
    · intro h _ hh; simp [off h hh]
    · simp
  rw [autocorrelation] at hit
  simpa [four,g,χ] using (Complex.ofReal_injective (hit.trans (Complex.ofReal_natCast p).symm))

theorem equal_lead (odd : (2:(ZMod p)) ≠ 0) (u : (ZMod p) → ℂ) (w v : ℂ)
    (hw : w ≠ 0) (hvw : ‖v‖ = ‖w‖)
    (h0 : u 0 = w * p) (a b : (ZMod p))
    (h1 : u 1 = v * ∑ t, ZMod.stdAddChar (a*t^2+b*t))
    (hn : ¬ Magic ZMod.stdAddChar u) : a = 0 := by
  by_contra ha
  have hh := gauss odd a b ha
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h0' : u 0 ≠ 0 := by
    rw [h0]
    exact mul_ne_zero hw (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have h1' : u 1 ≠ 0 := by
    rw [h1]
    apply mul_ne_zero
    · intro h
      rw [h,norm_zero] at hvw
      exact hw (norm_eq_zero.mp hvw.symm)
    · intro h
      rw [h,norm_zero] at hh
      linarith
  obtain ⟨c,d,e⟩ := on_line odd u h0' h1' hn
  have E := congrArg norm (e 1)
  rw [h1,h0,norm_mul,norm_mul,norm_mul,AddChar.norm_apply,mul_one,Complex.norm_natCast,hvw] at E
  rw [mul_left_cancel₀ (norm_ne_zero_iff.mpr hw) E] at hh
  nlinarith

end
end AffinePhase

