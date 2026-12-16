/- A finite stopped experiment, with the exact reference-to-Born
   likelihood ratio retained on each leaf. -/
import RankTransfer
open Finset
namespace Stopping
noncomputable section

structure State where
  y : ℝ
  collision : ℝ
  alpha : ℝ

def B (x : State) := x.y^2 * x.collision
def active (δ : ℝ) (x : State) := 1/2 ≤ x.y ∧ x.y ≤ 3/2 ∧ B x < δ
def valid (x : State) := 0 ≤ x.y ∧ 0 ≤ x.collision ∧ 0 ≤ x.alpha ∧ x.alpha ≤ 1

def large (δ t : ℝ) (x : State) :=
  1/2 ≤ x.y ∧ x.y ≤ 3/2 ∧ 4*δ/9 ≤ x.collision ∧ t ≤ 1-x.alpha

open Classical in
def credit (δ t : ℝ) (x : State) := if large δ t x then x.y else 0

variable {n : ℕ}

def E (w f : Fin n → ℝ) : ℝ := ∑ i, w i * f i

structure Step (p C : ℝ) (x : State) (w z : Fin n → ℝ) (child : Fin n → State) : Prop where
  pos : ∀ i, 0 ≤ w i
  law : ∑ i, w i = 1
  mult : ∀ i, (child i).y = x.y * z i
  expectation : E w z = 1
  variance : E w (fun i => (z i-1)^2) ≤ (p-1)*x.collision
  fourth : E w (fun i => (z i)^4 * (child i).alpha) ≤ x.alpha + C*x.collision
  sectionMean : E w (fun i => B (child i)) = p*B x
  sectionCap : ∀ i, B (child i) ≤ p^2 * B x
  likelihood : ∀ i, z i ≤ p
  physical : ∀ i, valid (child i)

/-- The second index is computed from the leaves. Branching and the
    number of measurements may depend on the preceding record. -/
inductive Experiment (p C δ t : ℝ) : State → ℝ → Prop
  | done (x : State) (stop : ¬active δ x) : Experiment p C δ t x (credit δ t x)
  | measure (x : State) (go : active δ x) {n : ℕ}
      (w z r : Fin n → ℝ) (child : Fin n → State)
      (law : Step p C x w z child) (sub : ∀ i, Experiment p C δ t (child i) (r i)) :
      Experiment p C δ t x (E w r)

def L (p : ℝ) := 4*(3*p/2)^4
def K (p C : ℝ) := L p + 9*C/(4*(p-1))
def potential (p C δ : ℝ) (x : State) :=
  4*x.y-3-x.y^4*x.alpha-L p*(x.y-1)^2+K p C*(B x-p^2*δ)

variable {p C δ t : ℝ} {x : State} {w z : Fin n → ℝ} {child : Fin n → State}

theorem mean_y (h : Step p C x w z child) :
    E w (fun i => (child i).y) = x.y := by
  simp only [E,h.mult,mul_left_comm (w _) x.y,← mul_sum]
  exact (congrArg (x.y * ·) h.expectation).trans (mul_one _)

theorem var_y (h : Step p C x w z child) :
    E w (fun i => ((child i).y-1)^2) ≤ (x.y-1)^2+(p-1)*B x := by
  have e : E w (fun i => ((child i).y-1)^2) =
      x.y^2 * E w (fun i => (z i-1)^2) +
        (2*x.y^2-2*x.y) * E w z + (1-x.y^2) * ∑ i, w i := by
    simp only [E,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [h.mult]
    ring
  rw [e,h.expectation,h.law,B]
  linarith [mul_le_mul_of_nonneg_left h.variance (sq_nonneg x.y)]

theorem fourth_y (hc : 0 ≤ C) (hx : valid x) (ha : active δ x) (h : Step p C x w z child) :
    E w (fun i => (child i).y^4*(child i).alpha) ≤ x.y^4*x.alpha+9*C/4*B x := by
  have eq : E w (fun i => (child i).y^4*(child i).alpha) =
      x.y^4 * E w (fun i => (z i)^4*(child i).alpha) := by
    simp only [E,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [h.mult]
    ring
  rw [eq,B]
  have hy : x.y^2 ≤ 9/4 := by nlinarith [hx.1,ha.2.1]
  have pos : 0 ≤ x.y^2*C*x.collision := by have := hx.2.1; positivity
  linarith [mul_le_mul_of_nonneg_left h.fourth (show 0 ≤ x.y^4 by positivity),
    mul_le_mul_of_nonneg_right hy pos]

theorem drift (hp : 1 < p) (hc : 0 ≤ C) (hx : valid x) (ha : active δ x)
    (h : Step p C x w z child) :
    potential p C δ x ≤ E w (fun i => potential p C δ (child i)) := by
  have eq : E w (fun i => potential p C δ (child i)) =
      4*E w (fun i => (child i).y) - 3*(∑ i, w i) -
      E w (fun i => (child i).y^4*(child i).alpha) -
      L p*E w (fun i => ((child i).y-1)^2) +
      K p C*(E w (fun i => B (child i))-p^2*δ*(∑ i, w i)) := by
    simp only [E,potential,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have cancel : K p C*(p-1)*B x = (L p*(p-1)+9*C/4)*B x := by
    unfold K
    have hn : p-1 ≠ 0 := by linarith
    field_simp
  rw [eq,mean_y h,h.law,h.sectionMean,potential]
  linarith [fourth_y hc hx ha h,mul_le_mul_of_nonneg_left (var_y h)
    (show 0 ≤ L p by unfold L; positivity)]


theorem kpos (hp : 1 < p) (hc : 0 ≤ C) : 0 ≤ K p C := by
  have e : 0 < p-1 := by linarith
  unfold K L
  positivity

theorem leaf (hp : 1 < p) (hc : 0 ≤ C) (ht : 0 ≤ t) (hx : valid x)
    (cap : B x ≤ p^2*δ) (hy : x.y ≤ 3*p/2) (stop : ¬active δ x) :
    potential p C δ x ≤ 27/8*(credit δ t x + t*x.y) := by
  have y0 := hx.1
  have gap : 0 ≤ 1-x.alpha := by linarith [hx.2.2.2]
  have lin : 4*x.y-3 ≤ x.y^4 := by
    nlinarith [mul_nonneg (sq_nonneg (x.y-1))
      (show 0 ≤ x.y^2+2*x.y+3 by nlinarith)]
  have bound : potential p C δ x ≤ x.y^4*(1-x.alpha)-L p*(x.y-1)^2 := by
    rw [potential]
    linarith [mul_nonpos_of_nonneg_of_nonpos (kpos hp hc) (sub_nonpos.mpr cap)]
  refine bound.trans ?_
  by_cases ok : 1/2 ≤ x.y ∧ x.y ≤ 3/2
  · have big : 4*δ/9 ≤ x.collision := by
      have m : δ ≤ B x := le_of_not_gt (fun e => stop ⟨ok.1,ok.2,e⟩)
      unfold B at m
      linarith [mul_le_mul_of_nonneg_right (show x.y^2 ≤ 9/4 by
        nlinarith [ok.1,ok.2]) hx.2.1]
    have yn : x.y^4 ≤ 27/8*x.y := by
      have v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ y0 ok.2 3) y0
      linarith
    have q : x.y*(1-x.alpha) ≤ credit δ t x + t*x.y := by
      by_cases hit : t ≤ 1-x.alpha
      · rw [credit,if_pos (show large δ t x from ⟨ok.1,ok.2,big,hit⟩)]
        nlinarith [hx.2.2.1]
      · have miss : ¬large δ t x := fun h => hit h.2.2.2
        rw [credit,if_neg miss]
        nlinarith [lt_of_not_ge hit]
    linarith [mul_le_mul_of_nonneg_right yn gap,
      mul_nonneg (show 0 ≤ L p by unfold L; positivity) (sq_nonneg (x.y-1))]
  · have d : 1/4 ≤ (x.y-1)^2 := by
      by_cases h : 1/2 ≤ x.y
      · have := lt_of_not_ge (show ¬x.y ≤ 3/2 from fun e => ok ⟨h,e⟩)
        nlinarith
      · nlinarith [lt_of_not_ge h]
    have cy : 0 ≤ credit δ t x := by unfold credit; split <;> linarith
    have v := mul_le_mul_of_nonneg_left d (show 0 ≤ L p by unfold L; positivity)
    unfold L at v ⊢
    linarith [pow_le_pow_left₀ y0 hy 4,mul_nonneg (show 0 ≤ x.y^4 by positivity)
      hx.2.2.1,mul_nonneg ht y0]

theorem tree_bound (hp : 1 < p) (hc : 0 ≤ C) (ht : 0 ≤ t)
    {r : ℝ} (run : Experiment p C δ t x r) (hx : valid x)
    (cap : B x ≤ p^2*δ) (hy : x.y ≤ 3*p/2) :
    potential p C δ x ≤ 27/8*(r+t*x.y) := by
  induction run with
  | done x stop => exact leaf hp hc ht hx cap hy stop
  | measure x go w z r child h _ ih =>
    have u (i) := ih i (h.physical i)
      ((h.sectionCap i).trans (mul_le_mul_of_nonneg_left go.2.2.le (sq_nonneg p)))
      (by rw [h.mult]; nlinarith [h.likelihood i,hx.1,go.2.1])
    refine (drift hp hc hx go h).trans ?_
    have e : 27/8*(E w r + t*x.y) =
        E w (fun i => 27/8*(r i+t*(child i).y)) := by
      rw [← mean_y h]
      simp only [E,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    rw [e]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (u i) (h.pos i))

/-- Actual Born probability of a stopped record having both a large
    atom and a gap. The hypothesis is the one-step conditional data
    at every internal node of the finite experiment. -/
theorem survives (hp : 1 < p) (hc : 0 ≤ C) (hd : 0 < δ)
    (ε : ℝ) (hε : 0 < ε) (budget : K p C*p^2*δ ≤ ε/2)
    (hx : valid x) (unit : x.y=1) (small : x.collision < δ)
    (gap : ε ≤ 1-x.alpha) {r : ℝ} (run : Experiment p C δ (2*ε/27) x r) :
    2*ε/27 ≤ r := by
  have cap : B x ≤ p^2*δ := by rw [B,unit]; nlinarith [show 1 ≤ p^2 by nlinarith]
  have v := tree_bound hp hc (by positivity) run hx cap (by linarith)
  rw [potential,B,unit] at v
  linarith [mul_nonneg (kpos hp hc) hx.2.1]

end
end Stopping

#print axioms Stopping.survives

