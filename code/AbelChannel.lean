import AbelKraus
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Fidelity (joint power)

def rows {X Y : Type} (x : X) : Op (X × Y) Y where
  toFun F := row F x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def attach {X Y : Type} (v : Y → ℂ) : Op X (X × Y) where
  toFun f := pair f v
  map_add' _ _ := by funext t;simp [pair,add_mul]
  map_smul' _ _ := by funext t;simp [pair,mul_assoc]

def extendOp {X Y Z : Type} (A : Op X Y) : Op (X × Z) (Y × Z) where
  toFun := along A
  map_add' F G := by
    funext t
    exact congrFun (A.map_add (column F t.2) (column G t.2)) t.1
  map_smul' c F := by
    funext t
    exact congrFun (A.map_smul c (column F t.2)) t.1

def clip {I J : Type} (s : I → J) (j : J) : Op I I where
  toFun f x := if s x=j then f x else 0
  map_add' _ _ := by funext t;split <;> simp_all
  map_smul' _ _ := by funext t; dsimp;split <;> simp_all

/-- Typed finite circuits. The row and split operations are destructive
computational measurements, while clip retains coherences in a fiber. -/
inductive Exec : {X J : Type} → [AddCommGroup X] → [Fintype X] → [Fintype J] →
    {V : J → Type} → [∀ j, AddCommGroup (V j)] → [∀ j,Fintype (V j)] → (∀ j, Op X (V j)) → Prop
  | unitary {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
      (T : Clifford X Y) : Exec (fun _ : Unit => T.map.toLinearMap)
  | ancilla {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
      (v : Y → ℂ) (hv : Ray v) (hu : mass v=1) : Exec (fun _ : Unit => attach (X:=X) v)
  | random {X J : Type} [AddCommGroup X] [Fintype X] [Fintype J]
      (s : J → ℂ) (h : mass s=1) : Exec (fun j => s j • (LinearMap.id : Op X X))
  | read {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] :
      Exec (fun x : X => rows (Y:=Y) x)
  | mask {X I : Type} [AddCommGroup X] [AddCommGroup I] [Fintype X] [Fintype I] (s : X →+ I) :
      Exec (fun i => clip s i)
  | split {X I : Type} [AddCommGroup X] [AddCommGroup I] [Fintype X] [Fintype I]
      (s : X →+ I) (z : I → X) (hz : ∀ i, s (z i)=i) :
      Exec (fun i => pull s.ker.subtype (z i))
  | measure {X : Type} [AddCommGroup X] [Fintype X] {H : AddSubgroup (Label X)}
      (l : Lift H) : Exec l.proj
  | spectator {X J Z : Type} [AddCommGroup X] [AddCommGroup Z] [Fintype X] [Fintype J]
      [Fintype Z] {V : J → Type} [∀ j,Fintype (V j)]
      [∀ j,AddCommGroup (V j)] {A : ∀ j,Op X (V j)} (h : Exec A) :
      Exec (fun j => extendOp (Z:=Z) (A j))
  | bind {X J : Type} [AddCommGroup X] [Fintype X] [Fintype J] {V : J → Type}
      [∀ j,AddCommGroup (V j)] [∀ j,Fintype (V j)]
      {A : ∀ j,Op X (V j)} (h : Exec A) {L : J → Type} [∀ j,Fintype (L j)]
      {W : ∀ j,L j → Type} [∀ j i,AddCommGroup (W j i)] [∀ j i,Fintype (W j i)]
      {B : ∀ j i,Op (V j) (W j i)} (k : ∀ j,Exec (B j)) :
      Exec (fun t : Σ j,L j => (B t.1 t.2).comp (A t.1))
  | repeat {X J I : Type} [AddCommGroup X] [Fintype X] [Fintype I] [Fintype J]
      {V : J → Type} [∀ j,Fintype (V j)] [∀ j,AddCommGroup (V j)] {A : ∀ j,Op X (V j)} (h : Exec A) :
      Exec (batch (I:=I) A)

structure Channel (X J : Type) [AddCommGroup X] [Fintype X] [Fintype J]
    (V : J → Type) [∀ j,AddCommGroup (V j)] [∀ j,Fintype (V j)] where
  run : ∀ j,Op X (V j)
  program : Exec run
  total : Balanced run
  safe : ∀ j, Safe (run j)

namespace Channel
variable {J : Type} [Fintype J] {V : J → Type} [∀ j,Fintype (V j)] [∀ j,AddCommGroup (V j)]
  (A : Channel X J V)

def repetition (I : Type) [Fintype I] : Channel (I → X) (I → J) (fun s => ∀ i,V (s i)) where
  run := batch A.run
  program := .repeat A.program
  total := A.total.batch I
  safe s := together_safe _ (fun i => A.safe (s i))

def bind {L : J → Type} [∀ j,Fintype (L j)] {W : ∀ j,L j → Type}
    [∀ j i,Fintype (W j i)] [∀ j i,AddCommGroup (W j i)]
    (B : ∀ j,Channel (V j) (L j) (W j)) :
    Channel X (Σ j,L j) (fun t => W t.1 t.2) where
  run t := ((B t.1).run t.2).comp (A.run t.1)
  program := .bind A.program (fun j => (B j).program)
  total f g := by
    rw [Fintype.sum_sigma]
    refine Eq.trans ?_ (A.total f g)
    apply sum_congr rfl
    intro j _
    exact (B j).total (A.run j f) (A.run j g)
  safe t := ((B t.1).safe t.2).comp (A.safe t.1)

end Channel

end
end AbelPauli
#print axioms AbelPauli.Channel.repetition
#print axioms AbelPauli.Channel.bind
