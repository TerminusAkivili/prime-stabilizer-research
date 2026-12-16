/-
  A checker for binary outcome trees with Hermitian payoffs.  The output of
  the checker is an actual deterministic policy payoff, uniform in the input,
  and an upper bound on every randomized strategy, including aborts.
  No claim about the enumeration producing a particular game occurs here.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace SevenGame

structure M where
  a : ℤ
  d : ℤ
  r : ℤ
  i : ℤ
deriving DecidableEq, Repr

def M.plus (u v : M) : M := ⟨u.a+v.a,u.d+v.d,u.r+v.r,u.i+v.i⟩
def M.minus (u v : M) : M := ⟨u.a-v.a,u.d-v.d,u.r-v.r,u.i-v.i⟩
def M.scalar (n : ℤ) : M := ⟨n,n,0,0⟩
def M.positive (u : M) : Bool :=
  decide (0 ≤ u.a ∧ 0 ≤ u.d ∧ u.r^2 + u.i^2 ≤ u.a*u.d)
def M.below (u v : M) : Bool := (v.minus u).positive

/-- The upper-right matrix entry is r + i √(-1). -/
noncomputable def M.q (u : M) (x y : ℂ) : ℝ :=
  u.a*Complex.normSq x + u.d*Complex.normSq y +
  2*u.r*(x.re*y.re+x.im*y.im) + 2*u.i*(x.im*y.re-x.re*y.im)

theorem plus_q (u v : M) (x y : ℂ) :
    (u.plus v).q x y = u.q x y + v.q x y := by
  simp only [M.plus, M.q, Int.cast_add]
  ring

theorem minus_q (u v : M) (x y : ℂ) :
    (u.minus v).q x y = u.q x y - v.q x y := by
  simp only [M.minus, M.q, Int.cast_sub]
  ring

theorem scalar_q (x y : ℂ) (h : Complex.normSq x + Complex.normSq y = 1) (n : ℤ) :
    (M.scalar n).q x y = n := by
  simp only [M.q, M.scalar, Int.cast_zero]
  linear_combination (n:ℝ) * h

private theorem complete_square (a d r i u v w z : ℝ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : r^2+i^2 ≤ a*d) :
    0 ≤ a*(u*u+v*v)+d*(w*w+z*z)+2*r*(u*w+v*z)+2*i*(v*w-u*z) := by
  rcases ha.eq_or_lt with h|h
  · have hr : r = 0 := by rw [← h] at hb; nlinarith [sq_nonneg i]
    have hi : i = 0 := by rw [← h] at hb; nlinarith [sq_nonneg r]
    rw [← h, hr, hi]
    simpa using mul_nonneg hd (add_nonneg (mul_self_nonneg w) (mul_self_nonneg z))
  · apply nonneg_of_mul_nonneg_right _ h
    have p := mul_nonneg (sub_nonneg.mpr hb) (add_nonneg (sq_nonneg w) (sq_nonneg z))
    have k := add_nonneg (add_nonneg (sq_nonneg (a*u+r*w-i*z))
      (sq_nonneg (a*v+r*z+i*w))) p
    convert k using 1
    ring

theorem q_nonnegative (u : M) (hu : u.positive = true) (x y : ℂ) : 0 ≤ u.q x y := by
  simp only [M.positive, decide_eq_true_eq] at hu
  simp only [M.q,Complex.normSq_apply]
  apply complete_square
  · exact Int.cast_nonneg hu.1
  · exact Int.cast_nonneg hu.2.1
  · exact_mod_cast hu.2.2

theorem dominates {u v : M} (h : u.below v = true) (x y : ℂ) :
    u.q x y ≤ v.q x y := by
  rw [← sub_nonneg, ← minus_q]
  exact q_nonnegative _ h _ _

inductive Game where
  | terminal (m : M)
  | outcomes (l r : Game)
  | choose (l r : Game)

/-- Deterministic selections are made once, independently of x and y. -/
inductive Policy : Game → M → Prop where
  | pay (m : M) : Policy (.terminal m) m
  | both {l r : Game} {a b : M} : Policy l a → Policy r b → Policy (.outcomes l r) (a.plus b)
  | left {l r : Game} {a : M} : Policy l a → Policy (.choose l r) a
  | right {l r : Game} {a : M} : Policy r a → Policy (.choose l r) a

/-- The contributions have the common factor |F|²/16 removed. -/
inductive Run (x y : ℂ) : Game → ℝ → Prop where
  | fail (g : Game) : Run x y g 0
  | pay (m : M) : Run x y (.terminal m) (m.q x y)
  | both {l r : Game} {a b : ℝ} : Run x y l a → Run x y r b → Run x y (.outcomes l r) (a+b)
  | left {l r : Game} {a : ℝ} : Run x y l a → Run x y (.choose l r) a
  | right {l r : Game} {a : ℝ} : Run x y r a → Run x y (.choose l r) a
  | mix {g : Game} {a b t : ℝ} : 0 ≤ t → t ≤ 1 → Run x y g a → Run x y g b →
      Run x y g (t*a + (1-t)*b)

theorem Policy.realize {g m} (h : Policy g m) (x y : ℂ) : Run x y g (m.q x y) := by
  induction h with
  | pay m => exact .pay m
  | both _ _ hl hr => rw [plus_q]; exact .both hl hr
  | left _ h => exact .left h
  | right _ h => exact .right h

def check : Game → Option M
  | .terminal a => if a.positive then some a else none
  | .outcomes l r => (check l).bind fun a => (check r).map a.plus
  | .choose l r => (check l).bind fun a => (check r).bind fun b =>
    if a.below b then some b else if b.below a then some a else none

private theorem join_parts {l r : Game} {m : M} (h : check (.outcomes l r) = some m) :
    ∃ a b, check l = some a ∧ check r = some b ∧ a.plus b = m := by
  cases hl : check l <;> cases hr : check r <;> simp [check,hl,hr] at h
  exact ⟨_,_,rfl,rfl,h⟩

private theorem choice_parts {l r : Game} {m : M} (h : check (.choose l r) = some m) :
    ∃ a b, check l = some a ∧ check r = some b ∧
      (a.below b = true ∧ b = m ∨ b.below a = true ∧ a = m) := by
  cases hl : check l <;> cases hr : check r <;> simp [check,hl,hr] at h
  refine ⟨_,_,rfl,rfl,?_⟩
  split at h
  · exact .inl ⟨by assumption, Option.some.inj h⟩
  · split at h
    · exact .inr ⟨by assumption, Option.some.inj h⟩
    · contradiction

theorem exact_policy {g : Game} {m : M} (h : check g = some m) :
    Policy g m ∧ ∀ x y, 0 ≤ m.q x y := by
  induction g generalizing m with
  | terminal a =>
    simp only [check] at h
    split at h
    · cases h
      exact ⟨.pay _, q_nonnegative _ (by assumption)⟩
    · contradiction
  | outcomes l r il ir =>
    obtain ⟨a,b,ha,hb,rfl⟩ := join_parts h
    exact ⟨.both (il ha).1 (ir hb).1, fun x y => by
      rw [plus_q]; exact add_nonneg ((il ha).2 x y) ((ir hb).2 x y)⟩
  | choose l r il ir =>
    obtain ⟨a,b,ha,hb,q⟩ := choice_parts h
    rcases q with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact ⟨.right (ir hb).1, (ir hb).2⟩
    · exact ⟨.left (il ha).1, (il ha).2⟩

theorem bounds {x y : ℂ} {g : Game} {p : ℝ} {m : M} (h : Run x y g p)
    (c : check g = some m) : p ≤ m.q x y := by
  induction h generalizing m with
  | fail g => exact (exact_policy c).2 x y
  | pay a =>
    simp only [check] at c
    split at c
    · cases c; exact le_rfl
    · contradiction
  | both hl hr il ir =>
    obtain ⟨a,b,ha,hb,rfl⟩ := join_parts c
    rw [plus_q]
    exact add_le_add (il ha) (ir hb)
  | left h ih =>
    obtain ⟨a,b,ha,hb,q⟩ := choice_parts c
    rcases q with ⟨q,rfl⟩ | ⟨_,rfl⟩
    · exact le_trans (ih ha) (dominates q x y)
    · exact ih ha
  | right h ih =>
    obtain ⟨a,b,ha,hb,q⟩ := choice_parts c
    rcases q with ⟨_,rfl⟩ | ⟨q,rfl⟩
    · exact ih hb
    · exact le_trans (ih hb) (dominates q x y)
  | mix ht ht' _ _ ia ib =>
    have s := add_le_add (mul_le_mul_of_nonneg_left (ia c) ht)
      (mul_le_mul_of_nonneg_left (ib c) (sub_nonneg.mpr ht'))
    linarith

noncomputable def factor (a b : ℂ) := Complex.normSq (a*b*(a^4-b^4))
noncomputable def m3 (a b : ℂ) : ℝ :=
  (1 - (2*(a.re*b.re+a.im*b.im))^6 - (2*(a.re*b.im-a.im*b.re))^6 -
     (Complex.normSq a - Complex.normSq b)^6)/2

/- No appeal to a Bloch-coordinate convention outside this file is needed. -/
set_option maxHeartbeats 2800000 in
theorem invariant (a b : ℂ) (hn : Complex.normSq a + Complex.normSq b = 1) :
    m3 a b = 6 * factor a b := by
  unfold m3 factor
  conv_lhs =>
    arg 1
    arg 1
    arg 1
    arg 1
    rw [show (1 : ℝ) = (Complex.normSq a + Complex.normSq b)^6 by rw [hn, one_pow]]
  simp only [Complex.normSq_apply, show 4 = (2:ℕ)+2 from rfl,
    pow_add, pow_two, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

noncomputable def scaled (a b : ℂ) (g : Game) : Set ℝ :=
  {z | ∃ p, Run a b g p ∧ z = factor a b * p / 16}

theorem optimum {g : Game} {k : ℤ} (c : check g = some (.scalar k))
    (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) :
    Policy g (.scalar k) ∧ IsGreatest (scaled a b g) (k*m3 a b/96) := by
  have hp := (exact_policy c).1
  refine ⟨hp, ⟨_, hp.realize a b, ?_⟩, ?_⟩
  · rw [scalar_q a b h, invariant a b h]; ring
  · rintro z ⟨p,hp',rfl⟩
    have u := bounds hp' c
    rw [scalar_q a b h] at u
    rw [invariant a b h]
    have hf : 0 ≤ factor a b := Complex.normSq_nonneg _
    linarith [mul_le_mul_of_nonneg_left u hf]

end SevenGame
