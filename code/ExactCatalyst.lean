import ExactFlag
import SynthWire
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
open Matrix
open Weyl (Register)
variable {C : Type} [AddCommGroup C] [Fintype C] {c : C → ℂ} {U : Matrix Y X ℂ}

/-- A finite implementation with a common bound on the number of copies.
Each refined record acts by one scalar independent of the input. -/
def Catalyzes (p : ℕ) [Fact p.Prime] (c : C → ℂ) (A : Op X Y) :=
  ∃ (r : ℕ) (I : Type) (_ : Fintype I) (F : (cubes p).Θ → I → Op (X×C) (Y×C)),
    Allot (cubes p) r F ∧ ∀ i,∃ z : ℂ,∀ f,F () i (pair f c)=z • pair (A f) c

theorem catalytic_iff :
    Catalyzes p c A ↔
      ∃ (I : Type) (_ : Fintype I) (F : (cubes p).Θ → I → Op (X×C) (Y×C)),
        Raw (cubes p) F ∧ ∀ i,∃ z : ℂ,∀ f,F () i (pair f c)=z • pair (A f) c := by
  constructor
  · rintro ⟨r,I,i,F,h,t⟩;exact ⟨I,i,F,h.raw,t⟩
  rintro ⟨I,i,F,h,t⟩
  obtain ⟨r,q⟩ := h.allot
  exact ⟨r,I,i,F,q,t⟩

theorem implement_entries [DecidableEq X] (a : Elementary p X) (b : Elementary p Y)
    (m : Implements (cubes p)) (e : Admissible p (fun u : Y×X => U u.1 u.2)) (h : Uᴴ*U=1) :
    ∃ (n : ℕ) (c : Register p n → ℂ),mass c=1 ∧ Catalyzes p c (linear U) := by
  obtain ⟨n,c,T,massc,r⟩ := simultaneous e
  let S (i : Y) (j : X) := T (i,j)
  have f (i j) : S i j *ᵥ c=U i j • c := r.acts (i,j)
  have g (i j) : (S i j)ᴴ *ᵥ c=conj (U i j) • c := r.dual (i,j)
  have v : InRing p (Catalytic.replace S) := fun i j => r.entries (i.1,j.1) i.2 j.2
  obtain ⟨I,i,F,q,u⟩ := restricted m (both a (reg p n)) (both b (reg p n)) v
  refine ⟨n,c,massc,catalytic_iff.mpr ⟨I,i,F,q,fun j => ?_⟩⟩
  obtain ⟨z,w⟩ := u j
  exact ⟨z,fun x => (w _ (Catalytic.fixed U h S c f g x)).trans
    (congrArg (z • ·) (Catalytic.act U S c f x))⟩

theorem admissible_isometry [DecidableEq X] (a : Elementary p X) (b : Elementary p Y)
    (d : Deaconu p) (e : Admissible p (fun u : Y×X => U u.1 u.2)) (h : Uᴴ*U=1) :
    ∃ (n : ℕ) (c : Register p n → ℂ),mass c=1 ∧ Catalyzes p c (linear U) :=
  implement_entries a b (synthesis _ d) e h

theorem Catalyzes.discard {D : Op X (Z×Y)} (h : Catalyzes p c D)
    (r : Z → ℂ) (e : ∀ f,D f=pair r (A f)) : Catalyzes p c A := by
  obtain ⟨I,i,F,k,w⟩ := catalytic_iff.mp h
  have q := k.after (Direct.wire _ (AddEquiv.prodAssoc : (Z×Y)×C ≃+ Z×Y×C))
  refine catalytic_iff.mpr ⟨I×Z,inferInstance,_,q.seq (.free .read),?_⟩
  rintro ⟨j,t⟩
  obtain ⟨z,g⟩ := w j
  refine ⟨z*r t,fun x => ?_⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,g,map_smul,map_smul,e,wire_assoc]
  funext y
  change z*(r t*pair (A x) c y)=(z*r t)*pair (A x) c y
  rw [mul_assoc]

end
end Synthesis
#print axioms Synthesis.admissible_isometry
#print axioms Synthesis.Catalyzes.discard
