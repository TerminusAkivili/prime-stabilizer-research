import AbelFamily
import AbelTriMean
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Real Sector Descent
variable {n p b d l : ℕ} {a γ : ℝ} {s : X →+ Y}

def overhead (γ : ℝ) := fee γ + 3*fee γ^2
def allowance (n b : ℕ) (a : ℝ) := n*b + n^2*b^3 + n^⌈1/a⌉₊*b

theorem overhead_pos (hg : 0<γ) : 0<overhead γ :=
  add_pos_of_pos_of_nonneg (fee_pos hg) (by positivity)

theorem short_cost (hg : 0<γ) (A : X →+ Y) (z : X) (onA : Function.Surjective A)
    (hf : mass f=1) (h : a ≤ portion A z f) :
    a*rate d γ (pure (piece A z f)) ≤ overhead γ*rate d γ f :=
  (mul_le_mul_of_nonneg_right h (rate_nn d hg (pure_mass _))).trans
    ((piece_cost A z onA hg hf).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (rate_nn d hg hf)))

theorem line_sample (hd : 2≤d) (hg : 0<γ) (hp : 0<p)
    (h : Reading s n p b) (hx : ∀ x:X,d • x=0) (hf : mass f=1)
    {i : Y} (hi : a≤prob s f i) (j : Y) :
    ∃ v : Sample d n (allowance p b a),
      a * (family hd hg n (allowance p b a)).rate v ≤ overhead γ * rate d γ f ∧
      ∀ δ : ℝ, 4*√(dist v.f)≤δ → lineTest (prob s f i) (prob s f j) δ := by
  let M := AddSubgroup.zmultiples (j-i)
  let A := factorMap s M
  obtain ⟨z,hz⟩ := h.onto i
  have m : Fintype.card M ≤ p := single_upper hp (h.torsion _)
  have small : Fintype.card (multiples n A.ker)≤allowance p b a :=
    (h.small M).trans ((Nat.mul_le_mul_right b m).trans (by unfold allowance;omega))
  have x : ∀ v,s v=i → A v=A z := same_factor _ _ _ (by rw [hz,sub_self];exact M.zero_mem)
  have y : ∀ v,s v=j → A v=A z := same_factor _ _ _ (by rw [hz];exact AddSubgroup.mem_zmultiples _)
  exact ⟨sectionSample A z f hx small,short_cost hg A z (factor_onto h.onto M) hf
    (hi.trans (piece_le _ _ _ _ _ x)),fun _ => piece_line _ _ _ hf i j x y⟩

theorem span_sample (hd : 2≤d) (hg : 0<γ) (hp : 0<p)
    (h : Reading s n p b) (hx : ∀ x:X,d • x=0) (hf : mass f=1) (ha : 0<a)
    {i : Y} (hi : a≤prob s f i) :
    ∃ v : Sample d n (allowance p b a),
      a * (family hd hg n (allowance p b a)).rate v ≤ overhead γ * rate d γ f ∧
      dist f ≤ (∑ j∈tail (law s hf) a,prob s f j)+dist v.f := by
  let T : Finset Y := tail (law s hf) a
  let U := univ \ T
  have large (j : Y) (hj : j∈U) : a≤prob s f j :=
    le_of_not_gt fun k => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ j,k⟩)
  have u : U.card≤⌈1/a⌉₊ := by
    have t := (sum_le_sum (fun j hj => large j hj)).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => mass_nonneg _)).trans_eq
        ((prob_total _ _).trans hf))
    rw [sum_const,nsmul_eq_mul] at t
    exact_mod_cast ((le_div_iff₀ ha).mpr t).trans (Nat.le_ceil _)
  obtain ⟨M,m,k⟩ := bounded_span hp h.torsion U i
  let A := factorMap s M
  obtain ⟨z,hz⟩ := h.onto i
  have small : Fintype.card (multiples n A.ker)≤allowance p b a :=
    (h.small M).trans ((Nat.mul_le_mul_right b (m.trans (Nat.pow_le_pow_right hp u))).trans
      (by unfold allowance;omega))
  have x : ∀ v,s v=i → A v=A z := same_factor _ _ _ (by rw [hz,sub_self];exact M.zero_mem)
  have e : ∀ j∈U, ∀ v,s v=j → A v=A z := fun j hj =>
    same_factor s M z (by rw [hz];exact k j hj)
  refine ⟨sectionSample A z f hx small,short_cost hg A z (factor_onto h.onto M) hf
    (hi.trans (piece_le _ _ _ _ _ x)),?_⟩
  have eq : (∑ j∈U,prob s f j)+(∑ j∈T,prob s f j)=1 :=
    (sum_sdiff (subset_univ T)).trans ((prob_total _ _).trans hf)
  change dist f ≤ (∑ j∈T,prob s f j)+dist (pure (piece A z f))
  linarith [piece_many _ _ _ f _ e,piece_close A z hf]

end
end AbelPauli
#print axioms AbelPauli.span_sample
#print axioms AbelPauli.line_sample
