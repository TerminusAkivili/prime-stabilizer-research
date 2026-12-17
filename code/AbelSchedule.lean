import AbelCodes
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
variable {A : Op X Y} {B : Op Y Z} {u a : Label X} {v b : Label Y} {w : Label Z}

variable {J I : Type} [Fintype I] [Fintype J] {p : ℕ}

def Elementary (p : ℕ) (X : Type) [AddCommGroup X] := ∀ x : X,p • x=0

/-- One fixed schedule. Projective measurements are simultaneous or
sequential, discards are read out, and an appended stabilizer must
belong to the same elementary prime system. -/
inductive Schedule (p : ℕ) : {X Y J : Type} → [AddCommGroup X] → [AddCommGroup Y] →
    [Fintype X] → [Fintype Y] → [Fintype J] → (J → Op X Y) → Prop
  | turn {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
      (T : Clifford X Y) : Schedule p (fun _ : Unit => T.map.toLinearMap)
  | side {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
      [Fintype X] [Fintype Y] [Fintype Z] (T : Clifford X Y) :
      Schedule p (fun _ : Unit => extendOp (Z:=Z) T.map.toLinearMap)
  | prep {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
      (s : Y → ℂ) (h : Ray s) (t : mass s=1) (e : Elementary p Y) :
      Schedule p (fun _ : Unit => attach (X:=X) s)
  | coin {X J : Type} [AddCommGroup X] [Fintype X] [Fintype J] (s : J → ℂ) (t : mass s=1) :
      Schedule p (fun j => s j • (LinearMap.id : Op X X))
  | read {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] :
      Schedule p (fun j : X => rows (Y:=Y) j)
  | mask {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
      (s : X →+ Y) : Schedule p (fun i => clip s i)
  | split {X I : Type} [AddCommGroup X] [AddCommGroup I] [Fintype X] [Fintype I]
      (s : X →+ I) (z : I → X) (hz : ∀ i,s (z i)=i) :
      Schedule p (fun i => pull s.ker.subtype (z i))
  | measure {X : Type} [AddCommGroup X] [Fintype X] {H : AddSubgroup (Label X)}
      (l : Lift H) : Schedule p l.proj
  | reindex {X Y I J : Type} [AddCommGroup X] [AddCommGroup Y]
      [Fintype X] [Fintype Y] [Fintype I] [Fintype J] {F : I → Op X Y}
      (a : Schedule p F) (e : J ≃ I) : Schedule p (fun j => F (e j))
  | seq {X Y Z I J : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
      [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]
      {F : I → Op X Y} {G : J → Op Y Z} (a : Schedule p F) (b : Schedule p G) :
      Schedule p (fun t : I × J => (G t.2).comp (F t.1))

theorem parallel_one {D : Unit → Op X Y} : Parallel D :=
  fun ⟨⟩ ⟨⟩ _ _ _ _ h => h

omit [Fintype J] in
theorem parallel_coin (s : J → ℂ) :
    Parallel (fun j => s j • (LinearMap.id : Op X X)) := by
  intro i j hi _ u v h
  have ni : s i≠0 := by intro e; dsimp only at hi;rw [e,zero_smul] at hi; contradiction
  have k := h.scale (s i)⁻¹
  rw [inv_smul_smul₀ ni] at k
  exact k.scale (s j)

structure Regular (F : J → Op X Y) : Prop where
  safe : ∀ j,Safe (F j)
  balanced : Balanced (V:=fun _ => Y) F
  parallel : Parallel F

theorem regular_channel (T : Channel X J (fun _ => Y)) (h : Parallel T.run) :
    Regular T.run := ⟨T.safe,T.total,h⟩

theorem Regular.seq {F : I → Op X Y} {G : J → Op Y Z} (a : Regular F) (b : Regular G) :
    Regular (fun t : I × J => (G t.2).comp (F t.1)) := by
  refine ⟨fun t => (b.safe _).comp (a.safe _),?_,a.parallel.seq b.parallel a.safe b.safe⟩
  intro f g
  rw [Fintype.sum_prod_type]
  exact (sum_congr rfl fun i _ => b.balanced (F i f) (F i g)).trans (a.balanced f g)

theorem Schedule.regular {F : I → Op X Y} (h : Schedule p F) : Regular F := by
  induction h with
  | turn T => exact regular_channel (.turn T) parallel_one
  | side T => exact regular_channel ((Channel.turn T).withSide _) parallel_one
  | prep _ a b _ => exact regular_channel (.prep _ a b) parallel_one
  | coin s t => exact regular_channel (.coin _ s t) (parallel_coin s)
  | read => exact regular_channel (.read _ _) (parallel_read _ _)
  | mask s => exact regular_channel (.mask s) (parallel_mask s)
  | split s z hz => exact regular_channel (.split s z hz) (parallel_split s z)
  | measure l => exact regular_channel (.pause l) l.parallel
  | @reindex X Y I J _ _ _ _ _ _ F _ e a =>
    exact ⟨fun j => a.safe (e j),fun f g =>
      (e.sum_comp (fun i => bracket (F i f) (F i g))).trans (a.balanced f g),
      fun i j => a.parallel (e i) (e j)⟩
  | seq _ _ a b => exact a.seq b

end
end AbelPauli
#print axioms AbelPauli.Schedule.regular
