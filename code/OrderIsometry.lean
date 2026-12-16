import OpenCorrection
open Deterministic Matrix
open Finset ComplexConjugate
namespace SplitSquares
noncomputable section
variable {X I : Type} [Fintype X] [Fintype I] {p : ℕ}
variable {S : Subring (X → ℂ)} {D : Subring ℝ}

variable (E : Chart D S I)
def adj (z : S) : S := ⟨star z.val, E.star_mem _ z.property⟩
def unitTrace : S := ⟨E.half,E.integral⟩

variable {m n : Type} [Fintype n] [DecidableEq n] [Fintype m]
variable {J : Type} [Fintype J]

def stack (q : J → Matrix n n ℂ) : Matrix (J × n) n ℂ :=
  Matrix.of (fun a b => q a.1 a.2 b)

omit [Fintype X] [Fintype I] [DecidableEq n] in
theorem stack_gram (q : J → Matrix n n ℂ) :
    (stack q)ᴴ * stack q = ∑ j, (q j)ᴴ * q j := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.sum_apply,Matrix.conjTranspose_apply,stack,Matrix.of_apply,
    Fintype.sum_prod_type]

theorem in_order (loc : Local D p) (d : S) (real : star d.val=d.val) :
    ∃ (l : S) (J : Type) (_ : Fintype J) (q : J → S),
    let t := -unitTrace E + d*l
    ∑ i, adj E (q i)*q i =
      -(l+adj E l+t+adj E t+adj E t*(1+d)*t) := by
  obtain ⟨l,hl,hg⟩ := correction_squares E loc d.val d.property real
  obtain ⟨J,fj,v,hv,eq⟩ := list_of_squares hg
  letI := fj
  refine ⟨⟨l,hl⟩,J,fj,fun i => ⟨v i,hv i⟩,?_⟩
  apply Subtype.ext
  exact (map_sum S.subtype (fun i => adj E ⟨v i,hv i⟩ * ⟨v i,hv i⟩) univ).trans eq.symm

/-- The order is supplied in split coordinates with its concrete
    star-preserving action on the input space. Every correcting block
    is obtained from that same order. -/
theorem extension (loc : Local D p) (B : Matrix m n ℂ)
    (φ : S →+* Matrix n n ℂ) (star_map : ∀ x, φ (adj E x) = (φ x)ᴴ)
    (d : S) (real : star d.val=d.val) (image : φ d = Bᴴ*B - 1) :
    ∃ (l : S) (J : Type) (_ : Fintype J) (q : J → S),
      let V := corrected B (φ (unitTrace E)) (φ l) (stack (fun j => φ (q j)))
      Vᴴ * V = 1 ∧ ∀ x : n → ℂ, (Bᴴ*B) *ᵥ x=x →
        V *ᵥ x = Sum.elim (B *ᵥ x) (0:J × n → ℂ) := by
  obtain ⟨l,J,fj,q,hg⟩ := in_order E loc d real
  letI := fj
  have tr : unitTrace E + adj E (unitTrace E) = 1 := Subtype.ext E.trace
  have ht : φ (unitTrace E) + (φ (unitTrace E))ᴴ = 1 := by
    rw [← star_map,← map_add,tr,map_one]
  have hc : φ (unitTrace E)*(Bᴴ*B-1)=(Bᴴ*B-1)*φ (unitTrace E) := by
    rw [← image,← map_mul,← map_mul,mul_comm]
  refine ⟨l,J,fj,q,corrected_isometry B _ _ _ ht hc ?_,fun x h =>
    correct_on_fixed_space B _ _ _ x h⟩
  dsimp only at hg ⊢
  rw [stack_gram]
  have t := congrArg φ hg
  simp only [map_sum,map_mul,map_neg,map_add,map_one,star_map,image] at t
  exact t

end
end SplitSquares
#print axioms SplitSquares.extension

