import SynthLinear
import SynthCompress
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {I J M X Y Z : Type} [Fintype I] [Fintype J] [Fintype M]
    [Fintype X] [Fintype Y] [Fintype Z] {f g : X → ℂ} {A : Op X Y} {B : Op Y Z}
    {F : I → Op X Y} {G : J → Op Y Z}

open Matrix Deterministic
open Weyl (Register)
variable {V : Matrix Y X ℂ}

omit [Fintype X] [Fintype Y] in
theorem InRing.sub {U : Matrix Y X ℂ} (a : InRing p U) (b : InRing p V) :
    InRing p (U-V) := fun i j => (ringP p).sub_mem (a i j) (b i j)

omit [Fintype X] [Fintype Y] in
theorem zero_ring : InRing p (0:Matrix Y X ℂ) := fun _ _ => (ringP p).zero_mem

omit [Fintype X] [Fintype Y] [Fintype I] [Fintype J] in
theorem InRing.block {U : Matrix Y J ℂ} {W : Matrix I X ℂ} {D : Matrix I J ℂ}
    (v : InRing p V) (u : InRing p U) (w : InRing p W) (d : InRing p D) :
    InRing p (fromBlocks V U W D) := by
  rintro (i|i) (j|j)
  · exact v _ _
  · exact u _ _
  · exact w _ _
  exact d _ _

omit [Fintype Y] in
theorem InRing.dilate [DecidableEq Y] (v : InRing p V) : InRing p (dilation V) :=
  zero_ring.block v.adj v (identity_ring.sub (v.mul v.adj))

theorem widen (p : ℕ) [Fact p.Prime] (X : Type) [Fintype X] :
    ∃ n k,3≤n ∧ Nonempty ((X ⊕ Fin k) ≃ Register p n) := by
  let n := Fintype.card X+3
  let k := p^n-Fintype.card X
  have b : Fintype.card X≤p^n := (Nat.le_add_right _ 3).trans
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Fact.out:p.Prime).two_le n))
  refine ⟨n,k,Nat.le_add_left _ _,⟨Fintype.equivOfCardEq ?_⟩⟩
  rw [Fintype.card_sum,Fintype.card_fin,reg_size]
  exact Nat.add_sub_of_le b

theorem widen_involution [DecidableEq X] [DecidableEq Z]
    (U : Matrix X X ℂ) (r : InRing p U) (h : Uᴴ=U) (m : U*U=1)
    (e : (X ⊕ I) ≃ Z) :
    ∃ W : Matrix Z Z ℂ,InRing p W ∧ Wᴴ*W=1 ∧ (W.det=1 ∨ W.det= -1) ∧
    ∀ i x,W (e i) (e (.inl x))=Sum.elim (fun j => U j x) 0 i := by
  let T := fromBlocks U 0 0 (1:Matrix I I ℂ)
  let W := reindex e e T
  have a : Tᴴ=T := by simp [T,fromBlocks_conjTranspose,h]
  have q : T*T=1 := by simp [T,fromBlocks_multiply,m,fromBlocks_one]
  have b : Wᴴ=W := by rw [show W=reindex e e T from rfl,conjTranspose_reindex,a]
  have g : W*W=1 := by
    unfold W;rw [reindex_apply,submatrix_mul_equiv,q,submatrix_one_equiv]
  have d := congrArg Matrix.det g
  rw [det_mul,det_one,← sq] at d
  have t : InRing p T := r.block zero_ring zero_ring identity_ring
  refine ⟨W,fun i j => t (e.symm i) (e.symm j),by rw [b,g],sq_eq_one_iff.mp d,?_⟩
  rintro (i|i) x <;> simp [W,T]

theorem square_extension [DecidableEq X] [DecidableEq Y]
    (v : InRing p V) (q : Vᴴ*V=1) :
    ∃ (n : ℕ) (W : Matrix (Register p n) (Register p n) ℂ)
      (a : X ↪ Register p n) (b : Y ↪ Register p n),
      3≤n ∧ InRing p W ∧ Wᴴ*W=1 ∧ (W.det=1 ∨ W.det= -1) ∧
      ∀ x,linear W (point (a x))=push b (linear V (point x)) := by
  obtain ⟨n,k,d,⟨e⟩⟩ := widen p (X ⊕ Y)
  obtain ⟨W,r,i,m,u⟩ := widen_involution _ v.dilate (dilation_hermitian V) (dilation_squared V q) e
  let a : X ↪ Register p n := ⟨fun x => e (.inl (.inl x)),
    e.injective.comp (Sum.inl_injective.comp Sum.inl_injective)⟩
  let b : Y ↪ Register p n := ⟨fun y => e (.inl (.inr y)),
    e.injective.comp (Sum.inl_injective.comp Sum.inr_injective)⟩
  refine ⟨n,W,a,b,d,r,i,m,fun x => pushed_eq b.injective (fun y => ?_) (fun z w => ?_)⟩
  · rw [linear_point,linear_point];exact u (.inl (.inr y)) (.inl x)
  obtain ⟨j,rfl⟩ := e.surjective z
  rw [linear_point]
  change W (e j) (e (.inl (.inl x)))=0
  rw [u]
  rcases j with (j|j)|j
  · rfl
  · exact (w ⟨j,rfl⟩).elim
  · rfl

end
end Synthesis
#print axioms Synthesis.square_extension
#print axioms Synthesis.widen_involution
