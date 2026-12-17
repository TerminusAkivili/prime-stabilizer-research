import SynthIsometry
import SynthNormal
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

open AllOutcomes (Space vector)

def blockOp (A : End ℂ (Space X)) : Op X X where
  toFun f := (A (vector f)).ofLp
  map_add' f g := by rw [show vector (f+g)=vector f+vector g from rfl,map_add];rfl
  map_smul' z f := by rw [show vector (z • f)=z • vector f from rfl,map_smul];rfl

theorem block_mem {T : End ℂ (Space X)}
    (b : ∀ i j,T (EuclideanSpace.basisFun X ℂ j) i ∈ ringP p) :
    InRing p (array (blockOp T)) := by
  intro i j
  have v : vector (point j)=EuclideanSpace.basisFun X ℂ j := by
    apply PiLp.ext;intro x
    change point j x=_
    rw [EuclideanSpace.basisFun_apply]
    by_cases e : x=j <;> simp [point,e]
  change T (vector (point j)) i∈_
  rw [v];exact b i j

theorem block_balanced {D : J → End ℂ (Space X)} (w : AllOutcomes.gram D=1) :
    Balanced (V:=fun _ => X) (fun j => blockOp (D j)) := by
  intro f g
  have q := AllOutcomes.gram_complete D 1 one_pos (by simpa)
    (vector f) (vector g)
  simp only [Nat.cast_one,inv_one,Complex.ofReal_one,one_mul,inner] at q
  exact q.symm

def pack {X Y I : Type} (D : I → Op X Y) : Op X (I×Y) where
  toFun f t := D t.1 f t.2
  map_add' f g := by funext t;rw [map_add];rfl
  map_smul' z f := by funext t;rw [map_smul];rfl

variable {D : J → Op X X}

theorem padded_balanced (e : J ↪ I) (v : Balanced (V:=fun _ => X) D) :
    Balanced (V:=fun _ => X) (Function.extend e D 0) := by
  intro f g
  rw [← v f g]
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro i d
    rw [Function.extend_apply' _ _ _ d]
    simp [bracket]
  · intro j;rw [e.injective.extend_apply]

omit [Fintype X] [Fintype I] [Fintype J] in
theorem pad_mem (e : J ↪ I) (v : ∀ j,InRing p (array (D j))) (i : I) :
    InRing p (array (Function.extend e D 0 i)) := by
  by_cases d : i∈Set.range e
  · obtain ⟨j,rfl⟩ := d;rw [e.injective.extend_apply];exact v j
  rw [Function.extend_apply' _ _ _ d]
  exact fun _ _ => (ringP p).zero_mem

omit [Fintype X] [Fintype I] [Fintype J] in
theorem pad_eval (e : J ↪ I) {a : J → ℂ} (v : ∀ j,D j f=a j • f) (i : I) :
    Function.extend e D 0 i f=Function.extend e a 0 i • f := by
  by_cases d : i∈Set.range e
  · obtain ⟨j,rfl⟩ := d;rw [e.injective.extend_apply,e.injective.extend_apply,v]
  rw [Function.extend_apply' _ _ _ d,Function.extend_apply' _ _ _ d,Pi.zero_apply,
    Pi.zero_apply,zero_smul];rfl

end
end Synthesis
#print axioms Synthesis.block_balanced
#print axioms Synthesis.padded_balanced
#print axioms Synthesis.pad_eval
