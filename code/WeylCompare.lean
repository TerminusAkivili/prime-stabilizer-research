import WeylFidelity
open Finset RankTransfer RegisterPath ComplexConjugate Fidelity
open scoped Classical
namespace Weyl
noncomputable section
attribute [local instance] Gauss.dualFinite
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [Fintype X]
    [AddCommGroup Y] [Module (ZMod p) Y] [Fintype Y] {f g : X → ℂ}

open PauliLine

/-- Lemma 6.1, with exactly the stated constant. -/
theorem compare (odd : (2:F)≠0) (hf : mass f=1) :
    gap p * distance p f ≤ 1 - alpha p f := by
  obtain ⟨H,hm,hs⟩ := extend p hf
  have hw := hm.weight odd hf (best_nn odd f) (fun _ h => best_bound odd f h)
  have e (v : Label p X) :
      gap p * (energy f v - (if v∈H then energy f v else 0)) ≤
        energy f v - (energy f v)^2 := by
    have hp : 0 ≤ energy f v := sq_nonneg _
    split
    · nlinarith [energy_le hf v]
    · next hv =>
        have t := not_lt.mp (mt (hs v) hv)
        nlinarith
  have t := sum_le_sum (s:=univ) (fun i _ => e i)
  rw [← Finset.mul_sum,sum_sub_distrib,sum_ite_mem,univ_inter,total hf,
    sum_sub_distrib,total hf] at t
  have d : 0 < (Fintype.card X:ℝ) := by positivity
  rw [alpha,distance,le_sub_comm,div_le_iff₀ d]
  linarith [mul_le_mul_of_nonneg_left hw (gap_pos p).le]

theorem alpha_eq_one (odd : (2:F)≠0) (hf : mass f=1) :
    alpha p f=1 ↔ Ray p f := by
  refine ⟨?_,fun h => ray_alpha h hf⟩
  intro ht
  have h := compare odd hf
  rw [ht,sub_self] at h
  have hd : distance p f=0 := le_antisymm
    (nonpos_of_mul_nonpos_right h (gap_pos _)) (distance_nn odd hf)
  obtain ⟨g,hg,u,e⟩ := (attained odd f).1
  have hv : g = bracket f g • f :=
    sub_eq_zero.mp ((mass_zero _).mp (by rw [residual hf,u,e]; exact hd))
  have hn : bracket f g ≠ 0 := by intro k; rw [k,zero_smul] at hv; exact hg.1 hv
  have t := scale_ray odd hg (inv_ne_zero hn)
  have he : (bracket f g)⁻¹ • g = f :=
    (congrArg (fun y : X → ℂ => (bracket f g)⁻¹ • y) hv).trans (inv_smul_smul₀ hn _)
  rwa [he] at t

omit [Module (ZMod p) X] [AddCommGroup X] in
theorem continuous_mass (X : Type) [Fintype X] : Continuous (fun f : X → ℂ => mass f) :=
  continuous_finset_sum _ (fun i _ => (continuous_apply i).norm.pow _)

variable (p X) in
theorem continuous_alpha : Continuous (fun f : X → ℂ => alpha p f) := by
  unfold alpha energy coeff bracket shift
  fun_prop

omit [AddCommGroup X] [Module (ZMod p) X] in
variable (X) in
theorem compact_unit : IsCompact {f : X → ℂ | mass f=1} := by
  apply (isCompact_closedBall (0 : X → ℂ) 1).of_isClosed_subset
    (isClosed_eq (continuous_mass X) continuous_const)
  intro f h
  change mass f=1 at h
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro x
  have e : ‖f x‖^2 ≤ mass f :=
    single_le_sum (f:=fun j => ‖f j‖^2) (fun _ _ => sq_nonneg _) (mem_univ _)
  nlinarith

variable (X) in
theorem compact_small (odd : (2:F) ≠ 0) {δ : ℝ} (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : X → ℂ, mass f=1 → alpha p f ≤ 3/4 →
      Stable p δ f (Real.exp (-c)) := by
  have hc := (compact_unit X).inter_right
    (isClosed_le (continuous_alpha p X) (continuous_const (y:=(3:ℝ)/4)))
  obtain ⟨c,hc,e⟩ := compact_rate odd hd _ hc (fun f hf => by
    refine ⟨hf.1,fun ray => ?_⟩
    have he : alpha p f ≤ 3/4 := hf.2
    rw [ray_alpha ray hf.1] at he
    norm_num at he)
  exact ⟨c,hc,fun f hf ha => e f ⟨hf,ha⟩⟩

end
end Weyl
#print axioms Weyl.compare
#print axioms Weyl.alpha_eq_one
#print axioms Weyl.compact_small
