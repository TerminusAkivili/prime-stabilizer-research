import LargeAtom
import Stopping
import Yields
open Finset Real Sector
namespace Descent
noncomputable section
open scoped Classical

/-- One family of systems at fixed exponent and a fixed allowance
    for extra factors. dist is stabilizer infidelity, gap is 1-alpha. -/
structure Family where
  S : Type*
  dist : S → ℝ
  gap : S → ℝ
  rate : S → ℝ
  nonneg : ∀ x, 0 ≤ rate x
  range : ∀ x, 0 ≤ dist x ∧ dist x ≤ 1
  gap_range : ∀ x, 0 ≤ gap x ∧ gap x ≤ 1
  factor : ℝ
  positive : 0 < factor
  lower : ∀ x, factor*dist x ≤ gap x
  upper : ∀ x, gap x ≤ 8*dist x

def Separated (U : Family) :=
  ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧ ∀ x : U.S, ε ≤ U.dist x → b ≤ U.rate x

/-- The actual sector law, before exposing another clock. -/
structure Law where
  I : Type
  [fin : Fintype I]
  P : I → ℝ
  pos : ∀ i, 0 ≤ P i
  total : ∑ i, P i = 1

attribute [instance] Law.fin

def collision (s : Law) := ∑ i, s.P i ^ 2
def tail (s : Law) (a : ℝ) := univ.filter fun i => s.P i < a

theorem atom (s : Law) {a : ℝ} (h : 2*a ≤ collision s) :
    ∃ i, 2*a ≤ s.P i := by
  by_contra! small
  have e : ∃ i, 0 < s.P i := by
    by_contra! no
    have b := sum_nonpos (s:=univ) (fun i _ => no i)
    linarith [s.total]
  obtain ⟨i,hi⟩ := e
  have b := sum_lt_sum (s:=univ) (f:=fun j => s.P j^2) (g:=fun j => 2*a*s.P j)
    (fun j _ => by simp only [sq]; exact mul_le_mul_of_nonneg_right (small j).le (s.pos j))
    ⟨i,mem_univ i,by simp only [sq]; exact mul_lt_mul_of_pos_right (small i) hi⟩
  rw [← mul_sum,s.total,mul_one] at b
  exact (not_lt.mpr h) b

/-- Section data only. The next family can have a larger allowance
    of bounded registers, depending on a. Factor C bounds the mean
    rate after using at most three copies, as in Yields.mean_bound. -/
structure Sections (U V : Family) (x : U.S) (s : Law) (i : s.I) (a C : ℝ) where
  line : s.I → V.S
  lineCost : ∀ j ∈ tail s a, a*V.rate (line j) ≤ C*U.rate x
  lineFlat : ∀ j ∈ tail s a, ∀ d : ℝ, 0 < d → 4*sqrt (V.dist (line j)) ≤ d →
    lineTest (s.P i) (s.P j) d
  τ : s.I → s.I
  injective : Function.Injective τ
  plane : s.I → V.S
  w : s.I → ℝ
  q : s.I → ℝ
  special : s.I → ℝ
  record : ∀ j ∈ retain (tail s a) τ, a^2*s.P j ≤ w j ∧ w j ≤ q j ∧
    0 ≤ special j ∧ special j ≤ s.P (τ j)^2
  disjoint : ∑ j ∈ retain (tail s a) τ, q j ≤ 1
  mean : ∑ j ∈ retain (tail s a) τ, q j*V.rate (plane j) ≤ C*U.rate x
  planeFlat : ∀ j ∈ retain (tail s a) τ, ∀ d : ℝ, 0 < d →
    8*sqrt (V.dist (plane j)) ≤ d → planeTest (w j) (q j) (special j) d
  span : V.S
  spanCost : a*V.rate span ≤ C*U.rate x
  lift : U.dist x ≤ ∑ j ∈ tail s a, s.P j + V.dist span

variable {U V : Family} {a C : ℝ}

/-- A uniform modulus at a large atom. There is no requirement that
    any one of the final plane records has appreciable probability. -/
theorem bounded_tail (low : Separated V) (ha : 0 < a) (ha1 : a ≤ 1)
    (hc : 0 < C) (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ (x : U.S) (s : Law) (i : s.I),
    2*a ≤ s.P i → Sections U V x s i a C → ε ≤ U.dist x → b ≤ U.rate x := by
  let d := a^2*ε/12
  have hd : 0 < d := by unfold d; positivity
  let z := min (ε/2) ((a*d/8)^2)
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨r,hr,sep⟩ := low z hz
  let b := min (a*r) (d*r) / C
  refine ⟨b,by dsimp [b]; positivity,?_⟩
  intro x s i hi E hx
  by_contra! bad
  have small := (lt_div_iff₀ hc).mp bad
  rw [mul_comm (U.rate x)] at small
  have h1 := small.trans_le (min_le_left _ _)
  have h2 := small.trans_le (min_le_right _ _)
  have flat (y : V.S) (h : V.rate y < r) :
      V.dist y < ε/2 ∧ 8*sqrt (V.dist y) ≤ a*d := by
    have lo : V.dist y < z := lt_of_not_ge (fun g => (not_lt.mpr (sep y g)) h)
    refine ⟨lo.trans_le (min_le_left _ _),?_⟩
    have v := sqrt_le_sqrt (lo.le.trans (min_le_right _ _))
    rw [sqrt_sq (by positivity)] at v
    linarith
  have lines (j) (hj : j ∈ tail s a) : lineTest (s.P i) (s.P j) (a*d) := by
    have c := (mul_lt_mul_iff_right₀ ha).mp ((E.lineCost j hj).trans_lt h1)
    apply E.lineFlat j hj _ (by positivity)
    linarith [(flat _ c).2,mul_pos ha hd]
  let cost j := d/r * V.rate (E.plane j)
  have cheap : ∑ j ∈ retain (tail s a) E.τ, E.q j*cost j ≤ d^2 := by
    dsimp [cost]
    simp only [mul_left_comm (E.q _) (d/r),← mul_sum]
    refine (mul_le_mul_of_nonneg_left (E.mean.trans h2.le) (by positivity : 0 ≤ d/r)).trans ?_
    field_simp
    exact le_rfl
  have v := large_atom s.P i s.pos s.total a d ha ha1 hd hi (tail s a)
    (fun j hj => (mem_filter.mp hj).2)
    (fun j hj => le_of_not_gt (fun lt => hj (mem_filter.mpr ⟨mem_univ _,lt⟩)))
    lines E.τ E.injective E.w E.q E.special cost
    (fun j hj => ⟨(E.record j hj).1,(E.record j hj).2.1,(E.record j hj).2.2.1,
      (E.record j hj).2.2.2,mul_nonneg (by positivity) (V.nonneg _)⟩) E.disjoint cheap (by
        intro j hj c
        have small : V.rate (E.plane j)<r := by
          change d/r*V.rate (E.plane j) < d at c
          field_simp at c
          exact c
        apply E.planeFlat _ hj _ hd
        exact (flat _ small).2.trans (mul_le_of_le_one_left hd.le ha1))
  have y := (flat _ ((mul_lt_mul_iff_right₀ ha).mp (E.spanCost.trans_lt h1))).1
  have bnd := mul_le_mul_of_nonneg_left (show ε/2 ≤ ∑ j ∈ tail s a, s.P j by
    linarith [E.lift]) (sq_nonneg a)
  dsimp [d] at v
  linarith

end
end Descent
