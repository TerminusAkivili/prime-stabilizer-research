import SpecPlaces
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace Spectral
variable {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    {I J : Type} [Fintype I] [Fintype J] {A : Matrix N N ℂ} {B : Matrix M N ℂ}

variable {v : N → ℂ} {U V : Matrix N N ℂ}

def Acts (v : N → ℂ) (U : Matrix N N ℂ) :=
  ∃ z : ℂ,U *ᵥ v=z • v ∧ Uᴴ *ᵥ v=conj z • v

theorem Acts.scalar (z : ℂ) : Acts v (algebraMap ℂ _ z) := by
  refine ⟨z,?_,?_⟩
  · rw [Algebra.algebraMap_eq_smul_one,smul_mulVec,one_mulVec]
  rw [scalar_star,Algebra.algebraMap_eq_smul_one,smul_mulVec,one_mulVec]

omit [DecidableEq N] in
theorem Acts.add (a : Acts v U) (b : Acts v V) : Acts v (U+V) := by
  obtain ⟨x,u,k⟩ := a;obtain ⟨y,w,l⟩ := b
  exact ⟨x+y,by rw [add_mulVec,u,w,add_smul],
    by rw [conjTranspose_add,add_mulVec,k,l,map_add,add_smul]⟩

omit [DecidableEq N] in
theorem Acts.mul (a : Acts v U) (b : Acts v V) : Acts v (U*V) := by
  obtain ⟨x,u,k⟩ := a;obtain ⟨y,w,l⟩ := b
  exact ⟨x*y,by rw [← mulVec_mulVec,w,mulVec_smul,u,smul_smul,mul_comm],
    by rw [conjTranspose_mul,← mulVec_mulVec,k,mulVec_smul,l,smul_smul,map_mul]⟩

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 660000 in
theorem action (h : InRing p A) (σ : Place p) (u : Acts v (place h σ (gen p A)))
    (T : pencil p A) : Acts v (place h σ T) := by
  obtain ⟨T,e⟩ := T
  induction e using Algebra.adjoin_induction with
  | mem _ b =>
    rcases b with rfl|⟨z,g,rfl⟩
    · exact u
    change Acts v (place h σ (central A g))
    rw [place_scalar];exact .scalar _
  | algebraMap x =>
    have e : (⟨algebraMap (D p) (Matrix N N ℂ) x,(pencil p A).algebraMap_mem _⟩ : pencil p A)=
        central A (from_local x.property) := Subtype.ext (base_map x)
    rw [e,place_scalar];exact .scalar _
  | add x y hx hy a b =>
    have l := Acts.add a b
    rw [← (place h σ).map_add] at l
    exact l
  | mul x y hx hy a b =>
    have l := Acts.mul a b
    rw [← (place h σ).map_mul] at l
    exact l

def spectral (h : InRing p A) (a : A.IsHermitian) (σ : Place p) (i : N) :=
  ((place_hermitian h a σ).eigenvectorBasis i).ofLp

theorem spectral_ne (h : InRing p A) (a : A.IsHermitian) (σ : Place p) (i : N) :
    spectral h a σ i ≠ 0 := by
  intro e
  apply (place_hermitian h a σ).eigenvectorBasis.toBasis.ne_zero i
  exact PiLp.ext (fun j => congrFun e j)

theorem spectral_acts (h : InRing p A) (a : A.IsHermitian) (σ : Place p) (i : N)
    (T : pencil p A) : Acts (spectral h a σ i) (place h σ T) := by
  let u := place_hermitian h a σ
  have v := u.mulVec_eigenvectorBasis i
  refine action h σ ⟨(u.eigenvalues i:ℂ),v,?_⟩ T
  rw [u.eq,Complex.conj_ofReal]
  exact v

end Spectral

end
end Synthesis
#print axioms Synthesis.Spectral.spectral_acts
#print axioms Synthesis.Spectral.spectral_ne
