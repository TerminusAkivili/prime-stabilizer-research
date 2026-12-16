import SectorData
open Finset Real Stopping
namespace Descent
noncomputable section
open scoped Classical

def root (U : Family) (law : U.S → Law) (x : U.S) : Stopping.State :=
  ⟨1,collision (law x),1-U.gap x⟩

/-- Each terminal record has an actual probability and a state in
    the same family. The marked records are the ones counted by the
    stopped reference experiment after likelihood reweighting. -/
structure Stopped (U : Family) (law : U.S → Law) (x : U.S) (p C D δ t : ℝ) where
  J : Type
  [fin : Fintype J]
  prob : J → ℝ
  out : J → U.S
  pos : ∀ j, 0 ≤ prob j
  sum : ∑ j, prob j = 1
  selected : Finset J
  tag : ∀ j ∈ selected, 4*δ/9 ≤ collision (law (out j)) ∧ t ≤ U.gap (out j)
  run : Experiment p C δ t (root U law x) (∑ j ∈ selected, prob j)
  mean : ∑ j, prob j * U.rate (out j) ≤ D * U.rate x

attribute [instance] Stopped.fin

/-- Parameters of a single decrease of the exponent. All constants
    are uniform over the parent family. The allowance b' for the next
    family can depend on the cutoff for heavy sectors. -/
structure StepData (U : Family) (V : ℕ → Family) where
  law : U.S → Law
  p : ℝ
  C : ℝ
  D : ℝ
  prime : 1 < p
  bound : 0 ≤ C
  pos : 0 < D
  sections : ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ b' : ℕ,
    ∀ (x : U.S) (i : (law x).I), 2*a ≤ (law x).P i →
    Nonempty (Sections U (V b') x (law x) i a D)
  stop : ∀ (x : U.S) (δ t : ℝ), 0 < δ → δ < 1/4 →
    collision (law x) < δ → Nonempty (Stopped U law x p C D δ t)

variable {U : Family} {V : ℕ → Family}

theorem descend (E : StepData U V) (rec : ∀ b, Separated (V b)) : Separated U := by
  intro ε epos
  let g := U.factor*ε
  have gp : 0 < g := mul_pos U.positive epos
  let t := 2*g/27
  have tp : 0 < t := by unfold t; positivity
  have tg : t ≤ g := by unfold t; linarith
  let H := K E.p E.C*E.p^2
  have nn : 0 ≤ H := mul_nonneg (kpos E.prime E.bound) (sq_nonneg _)
  let δ := min (1/8) (g/2/(H+1))
  have dp : 0 < δ := by unfold δ; positivity
  have ds : δ < 1/4 := (min_le_left _ _).trans_lt (by norm_num)
  have budget : K E.p E.C*E.p^2*δ ≤ g/2 := by
    have v := (le_div_iff₀ (show 0 < H+1 by positivity)).mp
      (show δ ≤ g/2/(H+1) from min_le_right _ _)
    change H*δ ≤ _
    linarith
  let a := 2*δ/9
  have ap : 0 < a := by unfold a; positivity
  have ab : a ≤ 1 := by unfold a; linarith
  obtain ⟨b',sect⟩ := E.sections a ap ab
  obtain ⟨r,rp,rate⟩ := bounded_tail (U:=U) (rec b') ap ab E.pos (t/8) (by positivity)
  have key (y : U.S) (co : 4*δ/9 ≤ collision (E.law y)) (high : t ≤ U.gap y) :
      r ≤ U.rate y := by
    obtain ⟨i,hi⟩ := atom (E.law y) (a:=a) (by unfold a; linarith)
    obtain ⟨s⟩ := sect y i hi
    exact rate y _ i hi s (by linarith [U.upper y])
  have Dp := E.pos
  refine ⟨min r (t*r/E.D),by positivity,?_⟩
  intro x hx
  have high : g ≤ U.gap x :=
    (mul_le_mul_of_nonneg_left hx U.positive.le).trans (U.lower x)
  by_cases small : collision (E.law x) < δ
  · obtain ⟨S⟩ := E.stop x δ t dp ds small
    have vr : valid (root U E.law x) := by
      obtain ⟨l,u⟩ := U.gap_range x
      exact ⟨zero_le_one,sum_nonneg (fun _ _ => sq_nonneg _),
        sub_nonneg.mpr u,sub_le_self _ l⟩
    have many : t ≤ ∑ j ∈ S.selected, S.prob j :=
      survives E.prime E.bound dp g gp budget vr rfl small
        (by change g ≤ 1-(1-U.gap x); linarith) S.run
    apply (min_le_right _ _).trans
    rw [div_le_iff₀ Dp,mul_comm (U.rate x)]
    refine (mul_le_mul_of_nonneg_right many rp.le).trans ?_
    rw [sum_mul]
    refine le_trans ?_ S.mean
    refine (sum_le_sum (g:=fun j => S.prob j * U.rate (S.out j))
      (fun j hj => mul_le_mul_of_nonneg_left
        (key _ (S.tag j hj).1 (S.tag j hj).2) (S.pos j))).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _ => mul_nonneg (S.pos j) (U.nonneg _))
  · exact (min_le_left _ _).trans (key x (by linarith) (tg.trans high))

theorem induction (U : ℕ → ℕ → Family) (base : ∀ b, Separated (U 0 b))
    (data : ∀ n b, StepData (U (n+1) b) (U n)) (n b : ℕ) : Separated (U n b) := by
  induction n generalizing b with
  | zero => exact base b
  | succ n ih => exact descend (data n b) ih

end
end Descent
#print axioms Descent.induction
