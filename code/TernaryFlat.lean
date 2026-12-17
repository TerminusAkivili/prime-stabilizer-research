import TernaryLogical
import StrangeClassify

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

open StrangePhase

def level (y : Q → ℂ) := ∀ i j,‖y i‖=‖y j‖
def magic (y : Q → ℂ) := ∀ u ∈ modes y,u=0
def equatorial (y : Q → ℂ) :=
  y≠0 ∧ magic y ∧ ∃ T : Clifford Q Q,level (T.map y)

theorem clockSum (y : Q → ℂ) :
    coeff y (lab 1 dz) = (‖y (wire 0)‖^2:ℝ) +
      (ω*((‖y (wire 1)‖^2:ℝ):ℂ) + conj ω*((‖y (wire 2)‖^2:ℝ):ℂ)) := by
  have term (j) : conj (y (wire j))*shift (lab 1 dz) y (wire j)=
      ch j*((‖y (wire j)‖^2:ℝ):ℂ) := by
    change conj (y (wire j))*(ch (dot (wire 1) (wire j))*y (wire j + -wire 0))=_
    rw [dot_one,one_mul,map_zero,neg_zero,add_zero,mul_left_comm,Complex.conj_mul',
      Complex.ofReal_pow]
  rw [coeff,bracket,wire_sum,term,term,term,ch_0,ch_1,ch_2,StrangeFourier.sq_bar,one_mul]

theorem clock_zero {x y z : ℝ} :
    (x:ℂ)+(ω*y+conj ω*z)=0 ↔ x=y ∧ y=z := by
  constructor
  · intro h
    have i := congrArg Complex.im h
    have r := congrArg Complex.re h
    simp [ω] at i r
    have a : Real.sqrt 3/2*(y-z)=0 := by linarith
    have e := sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left (by positivity))
    exact ⟨by linarith,e⟩
  rintro ⟨rfl,rfl⟩
  rw [bar];ring

theorem profile_zero (h : y≠0) : profile y p=0 ↔ coeff y (lab 1 p)=0 := by
  rw [profile,visibility,energy]
  simp [div_eq_zero_iff,(mass_pos h).ne']

theorem clock_flat (h : y≠0) : profile y dz=0 ↔ level y := by
  rw [profile_zero h,clockSum,clock_zero]
  constructor
  · rintro ⟨e,b⟩
    have e' := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e
    have b' := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp b
    have l (j : F) : ‖y (wire j)‖=‖y (wire 2)‖ := by
      rcases casesF j with rfl|rfl|rfl
      · exact e'.trans b'
      · exact b'
      · rfl
    intro i j
    obtain ⟨x,rfl⟩ := wire.surjective i
    obtain ⟨z,rfl⟩ := wire.surjective j
    exact (l _).trans (l _).symm
  intro e
  rw [e (wire 0) (wire 1),e (wire 1) (wire 2)]
  exact ⟨rfl,rfl⟩

theorem clock_turn (h : p≠0) : ∃ T : Clifford Q Q,axisMap T p=dz ∨ axisMap T p= -dz := by
  have v : (lab 1) p≠0 := (map_ne_zero_iff _ (lab 1).injective).mpr h
  have hp : (addOrderOf (lab 1 p)).Prime := by
    rw [addOrderOf_eq_prime ((elementary 1).labels _) v];decide
  obtain ⟨a⟩ := axis_exists hp
  obtain ⟨e⟩ := Elementary.equiv ((elementary 1).move a.tr) (elementary 1) a.tr.size.symm
  let T := a.tr.trans (Clifford.rename e)
  have z : (T.lab (lab 1 p)).1=0 := (congrArg e a.clock).trans (map_zero _)
  have d : (axisMap T p).1=0 := by
    rw [← axis_label] at z
    exact neg_eq_zero.mp z
  have g := (map_ne_zero_iff _ (axisMap T).injective).mpr h
  refine ⟨T,?_⟩
  generalize axisMap T p=u at d g ⊢
  obtain ⟨x,y,rfl⟩ := line_onto u
  have : x=0 := (map_eq_zero_iff _ wire.injective).mp d
  subst x
  rcases casesF y with rfl|rfl|rfl
  · exact (g rfl).elim
  · exact .inl rfl
  · exact .inr (by decide +kernel)

end

end Ternary
#print axioms Ternary.clock_flat
#print axioms Ternary.clock_turn
