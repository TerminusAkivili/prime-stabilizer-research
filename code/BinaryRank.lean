import RateDiff2
import RateExactDiff2
import AbelApprox
open Finset RankTransfer AbelPauli ComplexConjugate
open scoped Classical BigOperators
namespace Binary
noncomputable section
local notation "B" => ZMod 2
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod 2) ℂ)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z] {f g : X → ℂ}
open Planar FlatAnchor
open CubicBound (Samples poly)
variable {n k h m b : ℕ} {I L : Type} [Fintype I] [Fintype L]

open Postselect Real RegisterPath
open Fidelity (mass_scale mass_move triples triples_value)
variable {Ω : Type} [Nonempty Ω] (S : Ω → Spectrum)

def arrange (n : ℕ) : Samples 2 n ≃+ (Fin n → Triple 2) where
  toEquiv := triples 2 n
  map_add' _ _ := rfl

theorem rank_scaled {c : ℂ} (e : c≠0) (f : X → ℂ) : rank f≤rank (c • f) := by
  obtain ⟨u,h,r⟩ := rank_spec (c • f)
  have w : Decomposes (dict X) (Fin (rank (c • f))) f :=
    ⟨fun i => c⁻¹ • u i,fun i => (show Stab (u i) from h i).scale _,
      by rw [← Finset.smul_sum,r,inv_smul_smul₀ e]⟩
  simpa using rank_le w

include S in
theorem exact_rank (n : ℕ) :
    (2:ℝ)^((n:ℝ)/200) ≤ rank (copies n (cubicUnit 2)) := by
  have d : Decomposes (dict (Samples 2 n)) (Fin (rank (copies n (cubic (p:=2)))))
      (cubics 2 n) := by
    rw [← show (fun x => copies n (cubic (p:=2)) (arrange n x))=cubics 2 n from
      funext triples_value]
    exact terms_pull (arrange n) (rank_spec _)
  have h := Bounds.boundExactDiff2 S _ d
  rw [Fintype.card_fin] at h
  rw [copies_unit,rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_trans _ (Nat.cast_le.mpr (rank_scaled (pow_ne_zero n (normal_ne _)) _))
  convert h using 2
  ring

theorem normalized (corr : WireCorrelation (rectangles S)) (n : ℕ) :
    Bound (copies n (cubicUnit 2)) ((2:ℝ)^(-((n:ℝ)/5000))) := by
  by_cases e : n=0
  · subst n
    simpa [mass_copies,unit_cubic] using (Bound.trivial (copies 0 (cubicUnit 2)))
  have a : Bound (cubics 2 n) (mass (cubics 2 n)*(exp (n*((1/5000)*log 2)))⁻¹) :=
    Bounds.boundDiff2 S (Nat.pos_of_ne_zero e) corr
  have b : Bound (copies n (cubic (p:=2)))
      (mass (copies n (cubic (p:=2)))*(exp (n*((1/5000)*log 2)))⁻¹) := by
    rw [mass_move (triples 2 n) triples_value]
    exact a.move (arrange n) triples_value
  have t := b.scale (normal (Triple 2)^n)
  rw [← mul_assoc,← mass_scale,← copies_unit,mass_copies,unit_cubic,one_pow,one_mul,
    ← exp_neg] at t
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  convert t using 2
  ring

theorem fidelity (corr : WireCorrelation (rectangles S))
    (n : ℕ) (v : (Fin n → Triple 2) → ℂ) (hv : v≠0) :
    Weyl.fidelity (copies n (cubicUnit 2)) v ≤ rank v*(2:ℝ)^(-((n:ℝ)/5000)) :=
  (normalized S corr n).fidelity v hv

end
end Binary
#print axioms Binary.exact_rank
#print axioms Binary.normalized
#print axioms Binary.fidelity
