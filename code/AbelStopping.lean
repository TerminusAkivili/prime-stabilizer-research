import AbelLeaves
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

variable [Fact p.Prime]
theorem Lift.finite_stop (l : Lift H) (hp : ∀ x:H,p • x=0) (iso : H ≤ perp H)
    (d : ℕ) (hg : 0<γ) (hd : δ<1/4) (t : ℝ) (hf : mass f=1) (hy : 0≤y) :
    Nonempty (Leaves p d γ δ t y l f) := by
  generalize e : l.depth f δ y = k
  induction k using Nat.strong_induction_on generalizing f y with
  | h k ih =>
    by_cases a : active δ (l.stage f y)
    · haveI : Nonempty (Draw H) := Draw.available l f hf hd a
      let u := (Fintype.equivFin (Draw.SampleSpace H p)).symm
      let z (i) := Draw.likelihood hp l f (u i)
      let v (i) := Draw.result hp l f (u i)
      have hz (i) : 0 ≤ z i := mul_nonneg (Nat.cast_nonneg _) (mass_nonneg _)
      have sub (i) : Nonempty (Leaves p d γ δ t (y*z i) l (v i)) := by
        apply ih (l.depth (v i) δ (y*z i)) _ (Draw.unit hp l f (u i)) (mul_nonneg hy (hz i)) rfl
        rw [← e]; exact Draw.decrease l f hp iso hf a (u i)
      exact ⟨Leaves.join a (Draw.step hp l f iso u hf hy) hz (Draw.step_save hp l f u d hg hf)
        (fun i => Classical.choice (sub i))⟩
    exact ⟨Leaves.stop hf a⟩

/-- Actual Born weight of the selected records, with the constants of
the manuscript and the complete mean cost. -/
theorem Lift.stop_weight (l : Lift H) (hp : ∀ x:H,p • x=0) (iso : H ≤ perp H)
    (d : ℕ) (hg : 0<γ) (hf : mass f=1)
    (hd : 0 < δ) (ds : δ<1/4) {ε : ℝ} (he : 0<ε)
    (budget : K p (fourthCost p)*p^2*δ ≤ ε/2)
    (small : l.A f<δ) (gap : ε ≤ 1-alpha f) :
    ∃ R : Leaves p d γ δ (2*ε/27) 1 l f, 2*ε/27 ≤ ∑ j ∈ R.marked, R.pr j ∧
      ∑ j, R.pr j * rate d γ (R.out j) ≤ fee γ * rate d γ f := by
  obtain ⟨R⟩ := l.finite_stop hp iso d hg ds (2*ε/27) hf zero_le_one
  refine ⟨R,?_,R.mean hg⟩
  have r := R.run
  rw [one_mul] at r
  exact survives (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    (by unfold fourthCost;positivity) hd ε he budget
    ⟨zero_le_one,sum_nonneg (fun _ _ => sq_nonneg _),alpha_nn _,alpha_le hf⟩
    rfl small gap r

end
end AbelPauli
#print axioms AbelPauli.Lift.finite_stop
#print axioms AbelPauli.Lift.stop_weight
