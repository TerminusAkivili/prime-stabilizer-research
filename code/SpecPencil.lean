import SpecPID
import Mathlib.Analysis.Matrix.Spectrum
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace Spectral
variable {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    {I J : Type} [Fintype I] [Fintype J] {A : Matrix N N ℂ} {B : Matrix M N ℂ}

/-- D[ζ I,A], with its scalar subring R already expanded. -/
def pencil (p : ℕ) [Fact p.Prime] (A : Matrix N N ℂ) :=
  Algebra.adjoin (D p) (insert A (algebraMap ℂ (Matrix N N ℂ) '' (ringP p : Set ℂ)))

theorem center (A : Matrix N N ℂ) (h : z∈ringP p) :
    algebraMap ℂ (Matrix N N ℂ) z∈pencil p A :=
  Algebra.subset_adjoin (.inr ⟨_,h,rfl⟩)

def gen (p : ℕ) [Fact p.Prime] (A : Matrix N N ℂ) : pencil p A :=
  ⟨A,Algebra.subset_adjoin (.inl rfl)⟩

omit [Fact p.Prime] in
theorem base_map (u : D p) :
    algebraMap (D p) (Matrix N N ℂ) u=algebraMap ℂ _ (u.val:ℂ) := by
  rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one];rfl

theorem scalar_in (N : Type) [Fintype N] [DecidableEq N] (e : z∈ringP p) :
    InRing p (algebraMap ℂ (Matrix N N ℂ) z) := by
  intro i j;rw [algebraMap_matrix_apply];split
  · exact e
  exact (ringP p).zero_mem

theorem elements (h : InRing p A) {T : Matrix N N ℂ} (e : T∈pencil p A) :
    InRing p T := by
  induction e using Algebra.adjoin_induction with
  | mem _ v =>
    rcases v with rfl|⟨z,g,rfl⟩
    · exact h
    exact scalar_in _ g
  | algebraMap x => rw [base_map];exact scalar_in _ (from_local x.property)
  | add _ _ _ _ a b => exact fun i j => (ringP p).add_mem (a i j) (b i j)
  | mul _ _ _ _ a b => exact a.mul b

theorem scalar_star (z : ℂ) :
    (algebraMap ℂ (Matrix N N ℂ) z)ᴴ=algebraMap ℂ _ (conj z) := by
  rw [Algebra.algebraMap_eq_smul_one,conjTranspose_smul,conjTranspose_one,
    Algebra.algebraMap_eq_smul_one];rfl

theorem pencil_star (h : A.IsHermitian) {T : Matrix N N ℂ} (e : T∈pencil p A) :
    Tᴴ∈pencil p A := by
  induction e using Algebra.adjoin_induction with
  | mem _ v =>
    rcases v with rfl|⟨z,g,rfl⟩
    · rw [h.eq];exact (gen p _).property
    rw [scalar_star];exact center A (ring_star g)
  | algebraMap x => rw [base_map,scalar_star,Complex.conj_ofReal];exact center _ (from_local x.property)
  | add _ _ _ _ a b => rw [conjTranspose_add];exact (pencil p A).add_mem a b
  | mul _ _ _ _ a b => rw [conjTranspose_mul];exact (pencil p A).mul_mem b a

def dagger (h : A.IsHermitian) (T : pencil p A) : pencil p A :=
  ⟨T.valᴴ,pencil_star h T.property⟩

def restrict (h : InRing p A) : pencil p A →ₗ[D p] (N → N → Order p) where
  toFun T i j := ⟨T.val i j,by
    change _∈(Order p).toSubring
    rw [order_eq];exact elements h T.property i j⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finite_pencil (h : InRing p A) : Module.Finite (D p) (pencil p A) :=
  Module.Finite.of_injective (restrict h) (fun _ _ e => Subtype.ext
    (Matrix.ext fun i j => congrArg Subtype.val (congrFun (congrFun e i) j)))

instance torsion (p : ℕ) [Fact p.Prime] (A : Matrix N N ℂ) :
    IsTorsionFree (D p) (pencil p A) := by
  apply IsTorsionFree.of_smul_eq_zero
  intro x m e
  by_cases n : x=0
  · exact Or.inl n
  have b : (x.val:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (fun q => n (Subtype.ext q))
  refine Or.inr (Subtype.ext (Matrix.ext fun i j => ?_))
  have t : (x.val:ℂ)*m.val i j=0 :=
    congrArg (fun y : pencil p A => y.val i j) e
  exact (mul_eq_zero.mp t).resolve_left b

theorem basis_exists (h : InRing p A) :
    ∃ (I : Type) (_ : Fintype I),Nonempty (Basis I (D p) (pencil p A)) := by
  letI := finite_pencil h
  letI : Free (D p) (pencil p A) := Module.free_of_finite_type_torsion_free'
  exact ⟨Fin (finrank (D p) (pencil p A)),inferInstance,⟨Module.finBasis (D p) _⟩⟩

end Spectral

end
end Synthesis
#print axioms Synthesis.Spectral.elements
#print axioms Synthesis.Spectral.pencil_star
#print axioms Synthesis.Spectral.basis_exists
