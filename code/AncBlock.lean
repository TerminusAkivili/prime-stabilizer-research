import AncBasis
import AncTransfer
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
    [AddCommGroup Z] [Fintype Z] {f g : X → ℂ} {A : Op X Y} {B : Op Y Z}
    {u : Label X}
open Postselect (Triple cubic)
open RegisterPath (normal normal_sq normal_ne)
open Planar (cubicUnit unit_cubic)
variable {s : Bench p} {I J : Type} [Fintype I] [Fintype J]
    {F : s.Θ → I → Op X Y} {G : s.Θ → J → Op Y Z}
namespace Ancilla
local notation "𝔽" => ZMod p
local notation "χ" => ZMod.stdAddChar
open Matrix
variable {σ : ZMod p → (K p →+* ℂ)}

omit [AddCommGroup X] [Fintype X] in
theorem block {C : X → X → K p} (i j : X) (h : Encoded σ (C i j)) :
    ∃ D : Matrix 𝔽 𝔽 ℂ,(∀ a b,D a b∈localRing p) ∧
      ∀ t,D *ᵥ mode t=columnAt σ C t i j • mode t := by
  obtain ⟨B,r,q⟩ := h
  refine ⟨B+point i j • dc p,?_,fun t => ?_⟩
  · intro a b
    rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,dc,Matrix.of_apply]
    apply (localRing p).add_mem (r a b)
    apply (localRing p).mul_mem _ (local_inv p)
    unfold point;split <;> simp
  by_cases e : t=0 <;>
    simp [add_mulVec,smul_mulVec,dc_mode,q,columnAt,e]

omit [AddCommGroup X] in
theorem arrange {C : X → X → K p}
    (r : ∀ i j,Encoded σ (C i j)) :
    ∃ V : Op (𝔽×X) (𝔽×X),(∀ x y,V (point x) y∈localRing p) ∧
      ∀ t i,V (pair (mode t) (point i))=pair (mode t) (columnAt σ C t i) := by
  choose D a u using fun i j => block (σ:=σ) (C:=C) i j (r i j)
  let W : Matrix (𝔽×X) (𝔽×X) ℂ := Matrix.of fun y x => D x.2 y.2 y.1 x.1
  refine ⟨linear W,fun x y => by rw [linear_point];exact a _ _ _ _,fun t i => ?_⟩
  funext ⟨l,j⟩
  change (∑ x : 𝔽×X,D x.2 j l x.1*(mode t x.1*point i x.2))=mode t l*columnAt σ C t i j
  rw [Fintype.sum_prod_type]
  simp only [point,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,if_true]
  change (D i j *ᵥ mode t) l=_
  rw [u,Pi.smul_apply,smul_eq_mul,mul_comm]

end Ancilla

end
end Synthesis
#print axioms Synthesis.Ancilla.block
#print axioms Synthesis.Ancilla.arrange
