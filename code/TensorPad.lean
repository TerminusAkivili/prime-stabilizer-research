import TensorJoint
import SynthFrame
import SynthCompress
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix RankTransfer
variable {I J N : Type} [Fintype I] [Fintype J] [Fintype N]
    {g : I → ℂ} {c : J → ℂ} {T : I → Matrix J J ℂ}

open AbelPauli (point)
open Weyl (Register normalize)

omit [Fintype N] in
theorem push_ring (p : ℕ) [Fact p.Prime] (a : J → N) : InRing p (array (push a)) := by
  intro i j
  simp only [array,Matrix.of_apply,push_point,point]
  split <;> simp

theorem push_iso [DecidableEq J] (a : J → N) (h : Function.Injective a) :
    (array (push a))ᴴ * array (push a)=1 := by
  rw [gram_iff,linear_array]
  exact pushed_gram h

variable {E : Matrix N J ℂ} {A B : Matrix J J ℂ}

omit [Fintype N] in
theorem extend_star (E : Matrix N J ℂ) (A : Matrix J J ℂ) :
    (E*A*Eᴴ)ᴴ=E*Aᴴ*Eᴴ := by rw [conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem extend_commute [DecidableEq J] (h : Eᴴ*E=1) (b : Commute A B) :
    Commute (E*A*Eᴴ) (E*B*Eᴴ) := by
  have eq (M P : Matrix J J ℂ) : (E*M*Eᴴ)*(E*P*Eᴴ)=E*(M*P)*Eᴴ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Eᴴ E,h,
      Matrix.mul_one,Matrix.mul_assoc E M P]
  exact (eq A B).trans (by rw [b.eq,eq B A])

theorem extend_action [DecidableEq J] (h : Eᴴ*E=1) (u : A *ᵥ c=z • c) :
    (E*A*Eᴴ) *ᵥ Weyl.normalize (E *ᵥ c)=z • normalize (E *ᵥ c) := by
  unfold Weyl.normalize
  rw [mulVec_smul,mulVec_mulVec,Matrix.mul_assoc _ Eᴴ E,h,Matrix.mul_one,← mulVec_mulVec,
    u,mulVec_smul,smul_comm]

omit [Fintype I] in
theorem Concurrent.pad [DecidableEq J] (h : Concurrent p g c T) (b : Eᴴ*E=1)
    (m : InRing p E) :
    Concurrent p g (normalize (E *ᵥ c)) (fun i => E*T i*Eᴴ) := by
  refine ⟨fun i => (m.mul (h.entries i)).mul m.adj,fun i => extend_action b (h.acts i),
    fun i => ?_,fun i j => extend_commute b (h.commute i j),fun i j => ?_⟩
  · rw [extend_star];exact extend_action b (h.dual i)
  · rw [extend_star];exact extend_commute b (h.adjoint i j)

/-- Commuting normal realizations on a single register, with both
right and adjoint eigenvalue equations on the same unit catalyst. -/
theorem simultaneous (h : Admissible p g) :
    ∃ (n : ℕ) (c : Register p n → ℂ) (T : I → Matrix (Register p n) (Register p n) ℂ),
      mass c=1 ∧ Concurrent p g c T := by
  obtain ⟨L,t,k,a,e⟩ := RealLift.split h
  obtain ⟨J,j,u,W,f,r⟩ := combine t k a e
  obtain ⟨n,⟨i⟩⟩ := fit p J
  have m := push_iso i i.injective
  have q : array (push i) *ᵥ u≠0 := by
    intro d
    have b := congrArg (fun w => (array (push i))ᴴ *ᵥ w) d
    dsimp only at b
    rw [mulVec_mulVec,m,one_mulVec,mulVec_zero] at b
    exact f b
  exact ⟨n,_,_,Weyl.unit q,r.pad m (push_ring p i)⟩

end
end Synthesis
#print axioms Synthesis.extend_commute
#print axioms Synthesis.simultaneous
