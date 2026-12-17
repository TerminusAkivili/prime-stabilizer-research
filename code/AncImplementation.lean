import AncBlock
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

omit [AddCommGroup X] in
/-- An odd-prime unitary can be represented over ℤ[1/p] on one extra
qudit. The first nonzero Fourier mode returns unchanged. -/
theorem lift_square [DecidableEq X] (o : p≠2) {U : Matrix X X ℂ}
    (r : InRing p U) (m : Uᴴ*U=1) :
    ∃ V : Op (𝔽×X) (𝔽×X),(∀ x y,V (point x) y∈localRing p) ∧ Preserves V ∧
      ∀ i,V (pair (mode 1) (point i))=pair (mode 1) (linear U (point i)) := by
  obtain ⟨σ,e,l⟩ := readings o
  choose C a b using fun i j => encode l (r j i)
  have q (i : X) : (fun j => (C i j).val)=linear U (point i) := by
    funext j;rw [a,linear_point]
  have g (i j : X) : bracket (fun k => (C i k).val) (fun k => (C j k).val)=point j i := by
    rw [q,q,(gram_iff U).mp m,first_point]
  obtain ⟨V,d,u⟩ := arrange b
  refine ⟨V,d,pair_preserves u (columnAt_gram g),fun i => ?_⟩
  rw [u,← q]
  congr 1
  funext j
  rw [columnAt,if_neg one_ne_zero,e]
  rfl

theorem odd_square (s : Bench p) (o : p≠2) (d : Elementary p X)
    [DecidableEq X] {U : Matrix X X ℂ} (r : InRing p U) (m : Uᴴ*U=1) :
    Gate s (linear U) := by
  obtain ⟨V,b,u,t⟩ := lift_square o r m
  have f := both (field_site p) d
  have g := rational s o f f b u
  have a : Move s (fun x : X => ((1:𝔽),x)) :=
    Move.embed s d f fun _ _ h => congrArg Prod.snd h
  refine discard_left ((Gate.seq a ((turn s (fourier p)).side X)).seq g) (mode 1)
    (fun i => ?_)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,push_point,extend_point]
  exact t i

theorem odd_implements (s : Bench p) (o : p≠2) : Implements s := by
  intro X Y _ _ _ _ _ V e d v q
  obtain ⟨n,W,i,j,_,h,k,_,r⟩ := square_extension v q
  exact (odd_square s o (reg p n) h k).compress e d (reg p n) i.injective j.injective r

end Ancilla

end
end Synthesis
#print axioms Synthesis.Ancilla.lift_square
#print axioms Synthesis.Ancilla.odd_square
#print axioms Synthesis.Ancilla.odd_implements
