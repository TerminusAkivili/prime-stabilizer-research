/- Exact optimization in the four-input reduced amplitude model.
The achievable sets are defined by complex amplitudes and a test in
the clock basis and all three chirped Fourier bases. -/
import FourBorn
import FourMenu

namespace FourOptimal
open StrangePlan StrangeSmall FourBorn FourSearch FourTypes FourCatalog

theorem lists {w : ℕ} (hl : 1 ≤ w) (hu : w ≤ 4) : choices w = menu w := by
  have h : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> rfl

theorem allowed {w : ℕ} (hl : 1 ≤ w) (hu : w ≤ 4) {d : Axis} (hd : d ∈ choices w) :
    ok w d = true := by
  rw [lists hl hu] at hd
  exact List.all_eq_true.mp (every w) d hd

theorem axes {w : ℕ} (hl : 1 ≤ w) (hu : w ≤ 4) {d : Axis} (hd : d.valid 3) :
    ∃ e, e.valid 3 ∧ same 4 w d e ∧ ok w e = true := by
  obtain ⟨e,he,h⟩ := reduction hl hu hd
  have a := allowed hl hu he
  refine ⟨e,?_,h,a⟩
  simp only [ok,Bool.and_eq_true] at a
  exact a.1.1

theorem fixed_max : IsGreatest fixedSet (3/8) := by
  refine ⟨fixed_attains,?_⟩
  rintro x ⟨w,d,e,h₁,h₂,hd,he,rfl⟩
  have p : (scoreN w (fun _ => d) (fun _ _ => e) : ℝ) ≤ 486 := by
    exact_mod_cast (show scoreN w (fun _ => d) (fun _ _ => e) ≤ 486 from
      fixed_bound (allowed h₁ h₂ hd) he)
  rw [exact_total]
  linarith

theorem adaptive_max : IsGreatest adaptive (5/8) := by
  refine ⟨adaptive_attains,?_⟩
  rintro x ⟨w,d,e,h₁,h₂,hd,he,rfl⟩
  have f : scoreN w d e ≤ 810 :=
    adaptive_bound (fun s hs => allowed h₁ h₂ (hd s hs)) e he
  have p : (scoreN w d e : ℝ) ≤ 810 := by exact_mod_cast f
  rw [exact_total]
  linarith

#print axioms fixed_max
#print axioms adaptive_max
#print axioms axes
end FourOptimal
