import Deterministic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.Positivity
open Finset ComplexConjugate Set
namespace SplitSquares
noncomputable section
variable {X I : Type} (S : Subring (X → ℂ)) (D : Subring ℝ)

/-- A real subring with denominators supported on p. -/
structure Local (D : Subring ℝ) (p : ℕ) : Prop where
  gt : 1 < p
  inv : (p:ℝ)⁻¹ ∈ D
  den : ∀ r ∈ D, ∃ (k : ℕ) (a : ℤ), r*(p:ℝ)^k = a

def sq (v : X → ℂ) := star v * v

inductive Squares (S : Subring (X → ℂ)) : (X → ℂ) → Prop
  | root {v} : v ∈ S → Squares S (sq v)
  | add {u v} : Squares S u → Squares S v → Squares S (u+v)

variable {D S} {p : ℕ}

theorem local_dense (d : Local D p) : Dense (D : Set ℝ) := by
  apply D.toAddSubgroup.dense_of_not_isolated_zero
  intro ε h
  have hp : (1:ℝ) < p := by exact_mod_cast d.gt
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one h (inv_lt_one_of_one_lt₀ hp)
  exact ⟨_,D.pow_mem d.inv k,by positivity,hk⟩

theorem scalar_squares (d : Local D p) (r : ℝ) (hr : r ∈ D) (nonneg : 0 ≤ r) :
    ∃ (n : ℕ) (s : ℝ), s ∈ D ∧ r = n*s^2 := by
  obtain ⟨k,a,h⟩ := d.den r hr
  have hn : 0 ≤ (a:ℝ) := by rw [← h]; positivity
  have ha : 0 ≤ a := by exact_mod_cast hn
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt d.gt)
  refine ⟨a.natAbs*p^k, (p:ℝ)⁻¹ ^ k, D.pow_mem d.inv k,?_⟩
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_natAbs,abs_of_nonneg ha,← h,inv_pow]
  field_simp

theorem zero_squares : Squares S 0 := by simpa [sq] using Squares.root S.zero_mem

theorem repeated (v : X → ℂ) (h : Squares S v) (n : ℕ) : Squares S (n • v) := by
  induction n with
  | zero => simpa using (zero_squares (S:=S))
  | succ n ih => rw [succ_nsmul]; exact Squares.add ih h

theorem weighted (d : Local D p) (sm : ∀ r ∈ D, ∀ v ∈ S, r • v ∈ S)
    (r : ℝ) (hr : r ∈ D) (nonneg : 0 ≤ r) (v : X → ℂ) (hv : v ∈ S) :
    Squares S (r • sq v) := by
  obtain ⟨n,s,hs,e⟩ := scalar_squares d r hr nonneg
  have eq : r • sq v = n • sq (s • v) := by
    funext i
    simp only [sq,Pi.smul_apply,Pi.mul_apply,Pi.star_apply,Complex.real_smul,
      Complex.star_def,map_mul,Complex.conj_ofReal,nsmul_eq_mul,e,Complex.ofReal_mul,
      Complex.ofReal_natCast,Complex.ofReal_pow]
    all_goals ring
  rw [eq]
  exact repeated _ (Squares.root (sm s hs v hv)) _

theorem one_term (d : Local D p) (sm : ∀ r ∈ D, ∀ v ∈ S, r • v ∈ S)
    (r a : ℝ) (hr : r ∈ D) (ha : a ∈ D) (le : |a| ≤ r)
    (v : X → ℂ) (hv : v ∈ S) :
    Squares S (r • sq v + |a| • (1:X → ℂ) + a • (v+star v)) := by
  have absD : |a| ∈ D := by
    rcases le_total 0 a with h|h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; exact D.neg_mem ha
  have rem := weighted d sm (r-|a|) (D.sub_mem hr absD) (sub_nonneg.mpr le) v hv
  rcases le_total 0 a with h|h
  · have t := Squares.add rem (weighted d sm |a| absD (abs_nonneg a) _ (S.add_mem S.one_mem hv))
    convert t using 1
    rw [abs_of_nonneg h]
    funext i
    simp [sq,Complex.real_smul]
    ring
  · have t := Squares.add rem (weighted d sm |a| absD (abs_nonneg a) _ (S.sub_mem S.one_mem hv))
    convert t using 1
    rw [abs_of_nonpos h]
    funext i
    simp [sq,Complex.real_smul]
    ring

end
end SplitSquares

