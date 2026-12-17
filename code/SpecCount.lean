import SpecPID
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace Spectral
variable {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    {I J : Type} [Fintype I] [Fintype J] {A : Matrix N N ℂ} {B : Matrix M N ℂ}

variable {C : Type} [Ring C] [Algebra (D p) C]

theorem scalar_hom (σ : C →+* ℂ) (u : D p) (x : C) :
    σ (u • x)=(u.val:ℂ)*σ x := by
  rw [Algebra.smul_def,map_mul]
  exact congrArg (· * σ x) (D_map u (σ.comp (algebraMap (D p) C)))

theorem hom_sum (b : Basis I (D p) C) (x : C) (σ : C →+* ℂ) :
    σ x=∑ i,((b.repr x i).val:ℂ)*σ (b i) :=
  (congrArg σ (b.sum_repr x)).symm.trans (by simp only [map_sum,scalar_hom])

/-- A character is real-linear on the D-coordinates of the order.
The bound counts all characters, including conjugates. -/
theorem hom_card (b : Basis I (D p) C) (σ : J → C →+* ℂ)
    (h : Function.Injective σ) : Fintype.card J≤Fintype.card I := by
  let T := fun j => (σ j).toMonoidHom
  have inj : Function.Injective T := fun _ _ e => h (RingHom.ext (fun x => DFunLike.congr_fun e x))
  have d : LinearIndependent ℂ (fun j => fun i => σ j (b i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro f e
    apply Fintype.linearIndependent_iff.mp ((linearIndependent_monoidHom C ℂ).comp T inj) f
    funext x
    change (∑ j,f j • (fun t => σ j t)) x=0
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hom_sum b x,Finset.mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    have k : ∑ j,f j*σ j (b i)=0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun e i
    simp_rw [mul_left_comm (f _)]
    rw [← mul_sum,k,mul_zero]
  simpa only [Module.finrank_pi] using d.fintype_card_le_finrank

theorem hom_finite (b : Basis I (D p) C) : Finite (C →+* ℂ) := by
  apply Finite.of_not_infinite
  intro h
  let σ := Infinite.natEmbedding (C →+* ℂ)
  have e := hom_card b (fun j : Fin (Fintype.card I + 1) => σ j.val)
    (σ.injective.comp Fin.val_injective)
  rw [Fintype.card_fin] at e;omega

end Spectral

end
end Synthesis
#print axioms Synthesis.Spectral.hom_card
#print axioms Synthesis.Spectral.hom_finite
