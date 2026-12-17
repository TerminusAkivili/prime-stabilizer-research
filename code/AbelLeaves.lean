import AbelStep
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
open Stopping
variable {H : AddSubgroup (Label X)} {p d n : ℕ} {γ δ t y : ℝ} {l : Lift H}

/-- The stopped experiment with all its actual Born probabilities.
The reference likelihood y is kept outside the physical leaf law. -/
structure Leaves (p d : ℕ) (γ δ t y : ℝ) (l : Lift H) (f : X → ℂ) where
  I : Type
  [fin : Fintype I]
  pr : I → ℝ
  out : I → X → ℂ
  marked : Finset I
  pos : ∀ i,0 ≤ pr i
  sum : ∑ i, pr i=1
  unit : ∀ i,mass (out i)=1
  tag : ∀ i ∈ marked, 4*δ/9 ≤ l.A (out i) ∧ t ≤ 1-alpha (out i)
  run : Experiment p (fourthCost p) δ t (l.stage f y) (y * ∑ i ∈ marked, pr i)
  bound : ∑ i, pr i * saving d γ (out i) ≤ saving d γ f

attribute [instance] Leaves.fin

namespace Leaves
def stop (hf : mass f=1) (a : ¬active δ (l.stage f y)) :
    Leaves p d γ δ t y l f where
  I := Unit
  pr _ := 1
  out _ := f
  marked := if large δ t (l.stage f y) then univ else ∅
  pos _ := zero_le_one
  sum := by simp
  unit _ := hf
  tag i hi := by
    split at hi
    · next h => exact h.2.2
    simp at hi
  run := by
    have e := Experiment.done (p:=(p:ℝ)) (C:=fourthCost p) (t:=t) _ a
    apply Eq.mp (congrArg (Experiment p (fourthCost p) δ t (l.stage f y)) _) e
    unfold credit
    split <;> simp [Lift.stage]
  bound := by simp

variable {w z : Fin n → ℝ} {g : Fin n → X → ℂ}

def join (go : active δ (l.stage f y))
    (law : Step p (fourthCost p) (l.stage f y) w z (fun i => l.stage (g i) (y*z i)))
    (hz : ∀ i,0≤z i)
    (cost : (∑ i, w i*z i*saving d γ (g i)) ≤ saving d γ f)
    (R : ∀ i, Leaves p d γ δ t (y*z i) l (g i)) :
    Leaves p d γ δ t y l f where
  I := Σ i, (R i).I
  pr a := w a.1*z a.1 * (R a.1).pr a.2
  out a := (R a.1).out a.2
  marked := univ.sigma (fun i => (R i).marked)
  pos a := mul_nonneg (mul_nonneg (law.pos _) (hz _)) ((R a.1).pos _)
  sum := by
    rw [Fintype.sum_sigma]
    simp only [← mul_sum,Leaves.sum,mul_one]
    exact law.expectation
  unit a := (R a.1).unit _
  tag a ha := (R a.1).tag _ (mem_sigma.mp ha).2
  run := by
    let r (i : Fin n) := (y*z i)* ∑ j ∈ (R i).marked, (R i).pr j
    have e := Experiment.measure _ go w z r _ law (fun i => (R i).run)
    rw [sum_sigma]
    refine Eq.mp (congrArg (Experiment p (fourthCost p) δ t (l.stage f y)) ?_) e
    rw [E,mul_sum]
    exact sum_congr rfl fun i _ => by simp only [r,← mul_sum]; ring
  bound := by
    rw [Fintype.sum_sigma]
    refine le_trans ?_ cost
    refine sum_le_sum (fun i _ => ?_)
    simp only [mul_assoc,← mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (R i).bound (hz i)) (law.pos i)

theorem mean (R : Leaves p d γ δ t y l f) (hg : 0<γ) :
    ∑ i, R.pr i * rate d γ (R.out i) ≤ fee γ * rate d γ f := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (R.bound.trans (save_le _ _ _)) (fee_pos hg).le)
  rw [mul_sum]
  exact sum_le_sum fun i _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (rate_save d hg (R.unit i)) (R.pos _)

end Leaves

end
end AbelPauli
#print axioms AbelPauli.Leaves.join
#print axioms AbelPauli.Leaves.mean
