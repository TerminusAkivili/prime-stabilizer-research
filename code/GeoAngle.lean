import GeoLabel
import FidelityBound
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

open Board RankTransfer
variable {X Y : Type}

/-- Products of shared indices, with explicit padding by one-dimensional
spaces. A genuine common index uses at least two symbols at different points. -/
inductive Labels : {X : Type} → Board X → (X → ℂ) → ℝ → Prop
  | padding (X : Type) [Nonempty X] [Subsingleton X] (a b : Point) :
      Labels (duo a b) (link X) 0
  | pair (X : Type) [Fintype X] [Nontrivial X] (a b : Point) (h : a≠b) :
      Labels (duo a b) (link X) (dist2 a b * dim X)
  | prod {X Y : Type} {P : Board X} {Q : Board Y} {f : X → ℂ} {g : Y → ℂ}
      {r s : ℝ} (hf : Labels P f r) (hg : Labels Q g s) :
      Labels (P.join Q) (external f g) (r+s)

theorem pair_label (X : Type) [Fintype X] [Nonempty X] (a b : Point) (h : a ≠ b) :
    Labels (duo a b) (link X) (dist2 a b * dim X) := by
  rcases subsingleton_or_nontrivial X with hX|hX
  · have hd : dim X = 0 := by
      haveI : Unique X := uniqueOfSubsingleton (Classical.arbitrary X)
      simp [dim]
    rw [hd,mul_zero]
    exact .padding X a b
  · exact .pair _ _ _ h

variable {Ω : Type}

def cosineSq [Fintype X] (f g : X → ℂ) := ‖bracket f g‖^2/(mass f*mass g)

/-- Theorem 8.3 in nats on the complex plane, restricted to products
of wires. A zero target cost will be handled by Cauchy-Schwarz. -/
def AngleLaw (S : Ω → Ordinary) : Prop :=
  ∀ {X : Type} [Fintype X] {P : Board X} {f : X → ℂ} {w : ℝ},
  Labels P f w → 0 < w → 0 < width P.sites →
  ∀ g : X → ℂ, 0 < cosineSq f g →
    w ≤ sSup (Set.range (fun i => log ((S i).val P g))) +
      width P.sites * log ((cosineSq f g)⁻¹)

theorem to_cost {x w r d : ℝ} (hx : 0 < x) (hr : 0 < r) (hd : 0 < d)
    (h : x ^ (1/d) ≤ r * exp (w/d)) :
    log x ≤ w + d*log r := by
  have q := log_le_log (rpow_pos_of_pos hx _) h
  rw [log_rpow hx,log_mul hr.ne' (exp_pos _).ne',log_exp] at q
  field_simp at q
  linarith

theorem bound_angle [Fintype X] [Nonempty Ω] {S : Ω → Ordinary} (H : AngleLaw S)
    {P : Board X} {f g : X → ℂ} {w r : ℝ} (labels : Labels P f w)
    (hw : 0 ≤ w) (hd : 0 < width P.sites)
    (h : ∀ i, (S i).val P g ^ (1/width P.sites) ≤ r*exp (w/width P.sites)) :
    ‖bracket f g‖^2 ≤ r*mass f*mass g := by
  obtain ⟨j⟩ := ‹Nonempty Ω›
  have a := (S j).nonneg P g
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_left
    ((rpow_nonneg a _).trans (h j)) (exp_pos _)
  by_cases hb : bracket f g=0
  · rw [hb,norm_zero,zero_pow (by decide : 2≠0)]
    exact mul_nonneg (mul_nonneg hr (mass_nonneg f)) (mass_nonneg g)
  have m : 0 < mass f*mass g :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hb)) (Fidelity.cauchy f g)
  have hg : g ≠ 0 := by intro ht; apply hb; simp [bracket,ht]
  have hx (i : Ω) := (S i).price_lower P g hg
  have he : 1 ≤ r*exp (w/width P.sites) :=
    (one_le_rpow (hx j) (by positivity)).trans (h j)
  have hr' := pos_of_mul_pos_left (zero_lt_one.trans_le he) (exp_pos _).le
  rw [mul_assoc,← div_le_iff₀ m]
  change cosineSq f g ≤ r
  rcases hw.eq_or_lt with e|hw'
  · rw [← e,zero_div,exp_zero,mul_one] at he
    exact (div_le_one_of_le₀ (Fidelity.cauchy f g) m.le).trans he
  have k : 0 < cosineSq f g :=
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr hb)) m
  have v := H labels hw' hd g k
  have u : sSup (Set.range (fun i => log ((S i).val P g))) ≤ w + width P.sites*log r := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i,rfl⟩
    exact to_cost (zero_lt_one.trans_le (hx i)) hr' hd (h i)
  rw [log_inv] at v
  apply (log_le_log_iff k hr').mp
  exact le_of_mul_le_mul_left (by linarith) hd

end
end Planar.Geometry
#print axioms Planar.Geometry.bound_angle
