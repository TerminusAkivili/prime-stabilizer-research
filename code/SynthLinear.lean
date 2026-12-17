import SynthGate
import AbelGram
import Deterministic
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

open Matrix
/-- Matrix conventions use an output row and an input column. -/
def linear {X Y : Type} [Fintype X] (V : Matrix Y X ℂ) : Op X Y :=
  kernel (fun x => V x.2 x.1)

def array {X Y : Type} (A : Op X Y) := Matrix.of fun y x => A (point x) y
def InRing (p : ℕ) [Fact p.Prime] {X Y : Type} (V : Matrix Y X ℂ) :=
  ∀ y x,V y x∈ringP p
def Preserves {X Y : Type} [Fintype X] [Fintype Y] (A : Op X Y) :=
  ∀ f g,bracket (A f) (A g)=bracket f g

variable {V : Matrix Y X ℂ} {U : Matrix Z Y ℂ}

omit [Fintype Y] in
@[simp] theorem linear_apply (V : Matrix Y X ℂ) (f : X → ℂ) :
    linear V f=V *ᵥ f := rfl

omit [Fintype Y] in
theorem linear_point (V : Matrix Y X ℂ) (x : X) (y : Y) : linear V (point x) y=V y x :=
  congrFun (op_matrix (fun t : X×Y => V t.2 t.1)) (x,y)

omit [Fintype Y] in
@[simp] theorem linear_array (A : Op X Y) : linear (array A)=A := matrix_op A

omit [Fintype Y] in
@[simp] theorem array_linear (V : Matrix Y X ℂ) : array (linear V)=V := by
  ext y x;exact linear_point _ _ _

omit [Fintype Z] in
theorem linear_mul (U : Matrix Z Y ℂ) (V : Matrix Y X ℂ) :
    linear (U*V)=(linear U).comp (linear V) :=
  LinearMap.ext fun f => (Matrix.mulVec_mulVec f U V).symm

theorem linear_one [DecidableEq X] : linear (1:Matrix X X ℂ)=LinearMap.id :=
  LinearMap.ext fun f => Matrix.one_mulVec f

theorem linear_adj (V : Matrix Y X ℂ) : linear Vᴴ=adj (linear V) := by
  apply LinearMap.ext;intro g;funext x
  change (∑ y,Vᴴ x y*g y)=∑ y,conj (linear V (point x) y)*g y
  simp only [linear_point,conjTranspose_apply];rfl

omit [Fintype Y] in
theorem linear_injective : Function.Injective (linear (X:=X) (Y:=Y)) :=
  Function.LeftInverse.injective array_linear

theorem gram_iff [DecidableEq X] (V : Matrix Y X ℂ) :
    Vᴴ * V=1 ↔ Preserves (linear V) := by
  rw [← linear_injective.eq_iff,linear_mul,linear_adj,linear_one]
  constructor
  · intro h f g;rw [← pairing];exact congrArg (bracket f) (LinearMap.congr_fun h g)
  intro h
  apply LinearMap.ext;intro f;apply bracket_ext;intro g
  exact (pairing _ _ _).trans (h g f)

theorem Preserves.adjoint (h : Preserves A) (f : X → ℂ) : adj A (A f)=f :=
  bracket_ext fun g => (pairing _ _ _).trans (h g f)

theorem Preserves.mass (h : Preserves A) (f : X → ℂ) :
    RankTransfer.mass (A f)=RankTransfer.mass f :=
  Complex.ofReal_injective (by rw [← bracket_self,← bracket_self,h])

theorem Preserves.seq (a : Preserves A) (b : Preserves B) : Preserves (B.comp A) :=
  fun f g => (b _ _).trans (a f g)

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem InRing.adj (q : InRing p V) : InRing p Vᴴ :=
  fun i j => ring_star (q j i)

omit [Fintype X] [Fintype Z] in
theorem InRing.mul (a : InRing p U) (b : InRing p V) : InRing p (U*V) :=
  fun i j => (ringP p).sum_mem fun k _ => (ringP p).mul_mem (a i k) (b k j)

omit [Fintype Y] in
theorem InRing.apply (a : InRing p V) (e : ∀ i,f i∈ringP p) (y : Y) :
    (V *ᵥ f) y∈ringP p :=
  (ringP p).sum_mem fun x _ => (ringP p).mul_mem (a y x) (e x)

omit [Fintype X] in
theorem identity_ring [DecidableEq X] : InRing p (1:Matrix X X ℂ) := by
  intro x y;rw [Matrix.one_apply];split <;> simp

end
end Synthesis
#print axioms Synthesis.gram_iff
#print axioms Synthesis.InRing.mul
#print axioms Synthesis.Preserves.mass
