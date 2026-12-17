import SpecPencil
import SynthTrace
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace Spectral
variable {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    {I J : Type} [Fintype I] [Fintype J] {A : Matrix N N ℂ} {B : Matrix M N ℂ}

abbrev Place (p : ℕ) [Fact p.Prime] := K p →ₐ[ℚ] ℂ

def reduced (h : InRing p A) (T : pencil p A) : Matrix N N (K p) :=
  Matrix.of fun i j => ⟨T.val i j,sub_K (elements h T.property i j)⟩

def coerceM (p : ℕ) [Fact p.Prime] (N : Type) [Fintype N] [DecidableEq N] :
    Matrix N N (K p) →+* Matrix N N ℂ := (K p).subtype.mapMatrix

theorem coerce_inj : Function.Injective (coerceM p N) :=
  Matrix.map_injective (K p).subtype.injective

theorem coerce_reduced (h : InRing p A) (T : pencil p A) :
    coerceM p N (reduced h T)=T.val := rfl

def inField (h : InRing p A) : pencil p A →+* Matrix N N (K p) where
  toFun := reduced h
  map_one' := coerce_inj (by rw [map_one,coerce_reduced];rfl)
  map_zero' := coerce_inj (by rw [map_zero,coerce_reduced];rfl)
  map_add' a b := coerce_inj (by rw [map_add,coerce_reduced,coerce_reduced,coerce_reduced];rfl)
  map_mul' a b := coerce_inj (by rw [map_mul,coerce_reduced,coerce_reduced,coerce_reduced];rfl)

def place (h : InRing p A) (σ : Place p) : pencil p A →+* Matrix N N ℂ :=
  σ.toRingHom.mapMatrix.comp (inField h)

theorem place_apply (h : InRing p A) (σ : Place p) (T : pencil p A) (i j : N) :
    place h σ T i j=σ (reduced h T i j) := rfl

theorem place_star (h : InRing p A) (a : A.IsHermitian) (σ : Place p)
    (T : pencil p A) : place h σ (dagger a T)=(place h σ T)ᴴ := by
  ext i j
  rw [conjTranspose_apply,Complex.star_def,place_apply,place_apply]
  exact good_apply ((base_kron p).compatible (reduced h T j i).property) σ.toRingHom
    (x:=reduced h T j i) (y:=reduced h (dagger a T) i j) rfl rfl

theorem place_hermitian (h : InRing p A) (a : A.IsHermitian) (σ : Place p) :
    (place h σ (gen p A)).IsHermitian := by
  change _ᴴ=_
  rw [← place_star h a]
  exact congrArg _ (Subtype.ext a.eq)

def central (A : Matrix N N ℂ) (u : z∈ringP p) : pencil p A :=
  ⟨_,center A u⟩

theorem place_scalar (h : InRing p A) (σ : Place p) (u : z∈ringP p) :
    place h σ (central A u)=algebraMap ℂ _ (σ (⟨_,sub_K u⟩ : K p)) := by
  have d : reduced h (central A u)=algebraMap (K p) _ (⟨_,sub_K u⟩ : K p) := by
    ext i j
    change algebraMap ℂ (Matrix N N ℂ) z i j=_
    rw [algebraMap_matrix_apply,algebraMap_matrix_apply]
    split <;> rfl
  ext i j
  rw [place_apply,d,algebraMap_matrix_apply,algebraMap_matrix_apply]
  split <;> simp

end Spectral

end
end Synthesis
#print axioms Synthesis.Spectral.inField
#print axioms Synthesis.Spectral.place_hermitian
#print axioms Synthesis.Spectral.place_scalar
