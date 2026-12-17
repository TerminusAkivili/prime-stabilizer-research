import QuadraticSpin
import Mathlib.NumberTheory.SumFourSquares
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
namespace Qubit
open Weyl (Register)
open Complex
variable {d l : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
open Matrix

structure Model (d : ℕ) {X : Type} [Fintype X] [DecidableEq X] (A : Matrix X X ℂ) : Prop where
  entries : InRing 2 A
  herm : Aᴴ=A
  square : A*A=(d:ℂ) • 1
  tr : A.trace=0

variable [DecidableEq X] {A : Matrix X X ℂ}

theorem Model.relabel [DecidableEq Y] (h : Model d A) (e : X ≃ Y) :
    Model d (reindex e e A) := by
  refine ⟨fun i j => h.entries (e.symm i) (e.symm j),by rw [conjTranspose_reindex,h.herm],?_,?_⟩
  · rw [reindex_apply,submatrix_mul_equiv,h.square]
    change (d:ℂ) • (1:Matrix X X ℂ).submatrix e.symm e.symm=_
    rw [submatrix_one_equiv]
  exact (e.symm.sum_comp (fun x => A x x)).trans h.tr

theorem Model.eigen [Nonempty X] (h : Model d A) (n : 0<d) :
    ∃ c : X → ℂ,mass c=1 ∧ A *ᵥ c=surd d • c := by
  let B := A+surd d • 1
  have nz : B≠0 := by
    intro q
    have e := congrArg trace q
    rw [show B=A+surd d • 1 from rfl,trace_add,h.tr,zero_add,trace_smul,Matrix.trace_one,
      trace_zero,smul_eq_mul] at e
    exact mul_ne_zero (surd_ne n) (by exact_mod_cast Fintype.card_ne_zero) e
  have k : ∃ w : X → ℂ,B *ᵥ w≠0 := by
    by_contra! u
    exact nz (mulVec_injective (funext fun w => (u w).trans (zero_mulVec w).symm))
  obtain ⟨w,t⟩ := k
  have q : A *ᵥ (B *ᵥ w)=surd d • (B *ᵥ w) := by
    rw [show B=A+surd d • 1 from rfl,add_mulVec,smul_mulVec,one_mulVec,mulVec_add,mulVec_smul,
      mulVec_mulVec,h.square,smul_mulVec,one_mulVec,smul_add,smul_smul,← sq,surd_sq,add_comm]
  exact ⟨_,Weyl.unit t,by rw [Weyl.normalize,mulVec_smul,q,smul_comm]⟩

theorem model_three (x y z : ℤ) (e : x^2+y^2+z^2=(d:ℤ)) :
    ∃ A : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ,Model d A := by
  let B := (x:ℂ) • (1:Matrix Unit Unit ℂ)
  have s : B*B=(x:ℂ)^2 • 1 := by
    rw [show B=(x:ℂ) • 1 from rfl,Matrix.smul_mul,Matrix.one_mul,smul_smul,sq]
  have t : Bᴴ=B := by simp [B,conjTranspose_smul]
  refine ⟨spin B (rect y (-z)),spin_entries (scalar_entries (by simp)) (rect_ring _ _),
    spin_herm t _,?_,spin_tr _ _⟩
  rw [spin_sq s,rect_norm,Int.cast_neg,neg_sq,← add_assoc]
  exact congrArg (· • (1:Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ))
    (by exact_mod_cast e : (x:ℂ)^2+(y:ℂ)^2+(z:ℂ)^2=d)

abbrev Four := (Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)

theorem model_four (d : ℕ) : ∃ A : Matrix Four Four ℂ, Model d A := by
  obtain ⟨a,b,x,y,k⟩ := Nat.sum_four_squares d
  let D := (0:Matrix Unit Unit ℂ)
  let B := spin D (rect x y)
  have s : D*D=(0:ℂ) • 1 := by simp [D]
  have q : B*B=((x:ℂ)^2+(y:ℂ)^2) • 1 := by
    rw [show B=spin D (rect x y) from rfl,spin_sq s,rect_norm,zero_add];push_cast;rfl
  have u := spin_entries (A:=D) zero_ring (rect_ring x y)
  have t : Bᴴ=B := spin_herm (by exact conjTranspose_zero) _
  refine ⟨spin B (rect a b),spin_entries u (rect_ring _ _),spin_herm t _,?_,spin_tr _ _⟩
  rw [spin_sq q,rect_norm]
  push_cast
  have r : (x:ℂ)^2+y^2+((a:ℂ)^2+b^2)=d := by
    rw [add_comm,← add_assoc]
    exact_mod_cast k
  rw [r]

end Qubit

end
end Synthesis
#print axioms Synthesis.Qubit.Model.eigen
#print axioms Synthesis.Qubit.model_three
#print axioms Synthesis.Qubit.model_four
