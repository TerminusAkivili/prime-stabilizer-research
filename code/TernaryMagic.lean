import TernaryFlat

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

open AbelPauli RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {k h : Fin r → V n} {s t : W r} {v x z : V n} {f g : W n → ℂ}
    {K : AddSubgroup (Label (W n))}

variable {y y' : Q → ℂ} {m : ℤ} {A : Op (W n) Q} {a : Good k} {p : L}

theorem magic_iff (h : y≠0) : magic y ↔ ∀ v : L,v≠0 → profile y v≠1 := by
  constructor
  · intro a v n e
    exact ((map_ne_zero_iff _ (lab 1).injective).mpr n) (a _ ((visibility_one h).mp e))
  intro a u hu
  obtain ⟨v,rfl⟩ := (lab 1).surjective u
  by_cases n : v=0
  · rw [n,map_zero]
  exact (a _ n ((visibility_one h).mpr hu)).elim

theorem flat_iff (h : y≠0) :
    (∃ T : Clifford Q Q,level (T.map y)) ↔ ∃ v : L,v≠0 ∧ profile y v=0 := by
  constructor
  · rintro ⟨T,g⟩
    obtain ⟨v,e⟩ := (axisMap T).surjective dz
    refine ⟨v,(map_ne_zero_iff _ (axisMap T).injective).mp (by rw [e];exact four_ne.2.1),?_⟩
    rw [← profile_move T,e];exact (clock_flat (T.ne h)).mpr g
  rintro ⟨v,n,t⟩
  obtain ⟨T,e⟩ := clock_turn n
  refine ⟨T,(clock_flat (T.ne h)).mp ?_⟩
  rw [← profile_move T] at t
  rcases e with e|e
  · rwa [e] at t
  · rwa [e,profile_neg] at t

theorem four_iff (y : Q → ℂ) (r : ℝ) :
    (∃ v : L,v≠0 ∧ profile y v=r) ↔
      profile y dz=r ∨ profile y dx=r ∨ profile y dy=r ∨ profile y dw=r := by
  obtain ⟨x,z,t,w⟩ := four_ne
  constructor
  · rintro ⟨v,h,e⟩
    rcases four_lines v h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inr (.inl e)
    · rw [profile_neg] at e;exact .inr (.inl e)
    · exact .inl e
    · rw [profile_neg] at e;exact .inl e
    · exact .inr (.inr (.inl e))
    · rw [profile_neg] at e;exact .inr (.inr (.inl e))
    · exact .inr (.inr (.inr e))
    · rw [profile_neg] at e;exact .inr (.inr (.inr e))
  rintro (e|e|e|e)
  · exact ⟨_,z,e⟩
  · exact ⟨_,x,e⟩
  · exact ⟨_,t,e⟩
  · exact ⟨_,w,e⟩

theorem kind_ne {m a b c d : ℤ} (h : m≠0) :
    kind m a b c d≠0 ↔ (a=0 ∨ b=0 ∨ c=0 ∨ d=0) ∧
    a≠m*m ∧ b≠m*m ∧ c≠m*m ∧ d≠m*m := by
  unfold kind
  dsimp only
  split
  · rename_i e
    simp [h] at e
    simp;tauto
  rename_i e
  simp [h] at e
  have t : (a=0 ∨ b=0 ∨ c=0 ∨ d=0) ∧ a≠m*m ∧ b≠m*m ∧ c≠m*m ∧ d≠m*m := by tauto
  rw [iff_true_intro t,iff_true]
  split_ifs <;> decide

theorem OnGrid.eq0 (a : OnGrid m y) (h : 0<m) (p : L) :
    grid m y p=0 ↔ profile y p=0 := by
  rw [← Int.cast_eq_zero (α:=ℝ),a]
  simp [h.ne']

theorem OnGrid.eq1 (a : OnGrid m y) (h : 0<m) (p : L) :
    grid m y p=m*m ↔ profile y p=1 := by
  rw [← Int.cast_inj (α:=ℝ),a,Int.cast_mul,← sq,mul_eq_left₀ (by positivity)]

theorem OnGrid.any (a : OnGrid m y) (h : 0<m) (u : y≠0) :
    tag m y≠0 ↔ equatorial y := by
  have t : (∀ v : L,v≠0 → profile y v≠1) ↔ ¬∃ v : L,v≠0 ∧ profile y v=1 := by
    simp [not_exists]
  rw [tag,measure,kind_ne h.ne',equatorial,and_iff_right u,magic_iff u,flat_iff u,
    t,four_iff,four_iff]
  simp only [ne_eq,a.eq0 h,a.eq1 h,dy,dw,not_or]
  exact and_comm

end

end Ternary
#print axioms Ternary.OnGrid.any
