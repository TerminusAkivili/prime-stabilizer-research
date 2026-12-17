import SynthActual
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

/-- A fixed stock of copies for every source and every record. A free
step needs none. A load uses a whole block. Sequential steps split the
stock and all continuations get the same allotment. Unused copies are
untouched and may be ignored. -/
inductive Allot {p : ℕ} [Fact p.Prime] (s : Bench p) : {X Y J : Type} →
    [AddCommGroup X] → [AddCommGroup Y] → [Fintype X] → [Fintype Y] → [Fintype J] →
    ℕ → (s.Θ → J → Op X Y) → Prop
  | free {X Y J : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] [Fintype J]
      {G : J → Op X Y} (h : Schedule p G) : Allot s 0 (fun _ => G)
  | load {X : Type} [AddCommGroup X] [Fintype X] (n : ℕ) :
      Allot s n (fun t (_ : Unit) => attach (X:=X) (copies n (s.state t)))
  | idle {X Y J : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] [Fintype J]
      {F : s.Θ → J → Op X Y} {n m : ℕ} (h : Allot s n F) (b : n≤m) : Allot s m F
  | side {X Y J Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
      [Fintype X] [Fintype Y] [Fintype J] [Fintype Z] {F : s.Θ → J → Op X Y}
      {n : ℕ} (h : Allot s n F) : Allot s n (fun t j => extendOp (Z:=Z) (F t j))
  | adapt {X Y Z J : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
      [Fintype X] [Fintype Y] [Fintype Z] [Fintype J] {F : s.Θ → J → Op X Y}
      {M : J → Type} [∀ j,Fintype (M j)] {G : ∀ j,s.Θ → M j → Op Y Z}
      {n m : ℕ} (h : Allot s n F) (k : ∀ j,Allot s m (G j)) :
      Allot s (n+m) (fun t (i : Σ j,M j) => (G i.1 t i.2).comp (F t i.1))
  | rename {X Y I J : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
      [Fintype I] [Fintype J] {F : s.Θ → I → Op X Y} {n : ℕ} (h : Allot s n F) (b : J ≃ I) :
      Allot s n (fun t j => F t (b j))

variable {s : Bench p} {I J : Type} [Fintype I] [Fintype J]
    {F : s.Θ → I → Op X Y} {G : s.Θ → J → Op Y Z}

theorem Raw.allot (h : Raw s F) : ∃ n,Allot s n F := by
  induction h with
  | free h => exact ⟨0,.free h⟩
  | load n => exact ⟨n,.load n⟩
  | side _ a => obtain ⟨n,h⟩ := a;exact ⟨n,.side h⟩
  | adapt _ _ a b =>
    obtain ⟨n,h⟩ := a;choose m v using b
    exact ⟨n+univ.sup m,.adapt h (fun i => (v i).idle (le_sup (f:=m) (mem_univ _)))⟩
  | rename _ e a => obtain ⟨n,h⟩ := a;exact ⟨n,.rename h e⟩

theorem Allot.raw (h : Allot s n F) : Raw s F := by
  induction h with
  | free h => exact .free h
  | load n => exact .load n
  | idle _ _ a => exact a
  | side _ a => exact .side a
  | adapt _ _ a b => exact .adapt a b
  | rename _ e a => exact .rename a e

end
end Synthesis
#print axioms Synthesis.Allot.raw
#print axioms Synthesis.Raw.allot
