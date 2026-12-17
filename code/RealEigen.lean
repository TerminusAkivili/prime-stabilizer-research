import RealAction
import SynthLinear
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace RealLift
variable {I J : Type} [Fintype I] [Fintype J] {v : I → L} {M : Matrix I I ℝ}

theorem transpose_eigen (A : Matrix I I ℂ) (u : I → ℂ)
    (h : u≠0) (e : Aᵀ *ᵥ u=z • u) : ∃ w : I → ℂ,w≠0 ∧ A *ᵥ w=z • w := by
  have s : (A-z • 1).det=0 := by
    rw [← det_transpose,← exists_mulVec_eq_zero_iff]
    exact ⟨u,h,by rw [transpose_sub,transpose_smul,transpose_one,sub_mulVec,smul_mulVec,
      one_mulVec,e,sub_self]⟩
  obtain ⟨w,n,m⟩ := exists_mulVec_eq_zero_iff.mpr s
  rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at m
  exact ⟨w,n,m⟩

def complex {I J : Type} (E : Matrix J I ℝ) := E.map Complex.ofRealHom

omit [Fintype I] [Fintype J] in
theorem complex_mul {N : Type} [Fintype N] (E : Matrix J N ℝ) (F : Matrix N I ℝ) :
    complex (E*F)=complex E*complex F := Matrix.map_mul

theorem Represents.eigen {x : L} (u : Represents x v M) (n : v≠0) :
    ∃ w : I → ℂ,w≠0 ∧ complex M *ᵥ w=x.val • w := by
  let f : L →ₐ[ℚ] ℂ :=
    { __ := L.subtype
      commutes' := fun r => DFunLike.congr_fun (RingHom.ext_rat
        (L.subtype.comp (algebraMap ℚ L)) (algebraMap ℚ ℂ)) r }
  exact transpose_eigen _ (fun i => f (v i))
    (fun h => n (funext fun i => Subtype.ext (congrFun h i))) (funext (u f))

theorem transfer [DecidableEq I] (E : Matrix J I ℝ) (F : Matrix I J ℝ) (T : Matrix J J ℝ)
    (c : F*E=1) (d : T*E=E*M) (w : I → ℂ) (n : w≠0) (h : complex M *ᵥ w=z • w) :
    ∃ u : J → ℂ,u≠0 ∧ complex T *ᵥ u=z • u := by
  refine ⟨complex E *ᵥ w,?_,?_⟩
  · intro q
    have r := congrArg (fun t => complex F *ᵥ t) q
    have m : complex (1:Matrix I I ℝ)=1 := Matrix.map_one _ (map_zero Complex.ofRealHom)
      (map_one Complex.ofRealHom)
    dsimp only at r
    rw [mulVec_mulVec,← complex_mul,c,m,one_mulVec,mulVec_zero] at r
    exact n r
  rw [mulVec_mulVec,← complex_mul,d,complex_mul,← mulVec_mulVec,h,mulVec_smul]

/-- A real integral element in a Kroneckerian field is an eigenvalue of
a symmetric matrix over the localization. No graph realization is needed. -/
theorem real_witness (k : Kron L) (e : z∈L) (r : conj z=z) (h : IsIntegral (D p) z) :
    ∃ (J : Type) (_ : Fintype J) (T : Matrix J J ℂ) (u : J → ℂ),
      InRing p T ∧ Tᴴ=T ∧ u≠0 ∧ T *ᵥ u=z • u := by
  obtain ⟨I,i,v,M,li,n,m,d⟩ := represent e h
  obtain ⟨J,j,E,F,T,t,s,c,b⟩ := d.lift k r li m
  obtain ⟨w,q,f⟩ := d.eigen n
  obtain ⟨u,a,o⟩ := transfer E F T c b w q f
  refine ⟨J,j,complex T,u,(fun i j => from_local (t i j)),?_,a,o⟩
  ext i j
  have g : T j i=T i j := congrArg (fun X : Matrix J J ℝ => X i j) s
  change conj (T j i:ℂ)=(T i j:ℂ)
  rw [Complex.conj_ofReal,g]

end RealLift

end
end Synthesis
#print axioms Synthesis.RealLift.real_witness
