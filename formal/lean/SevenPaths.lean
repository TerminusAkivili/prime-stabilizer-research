/- Check the alignment at every edge where a plan changes charts.
No equality of keys is used to infer equality of signed groups. -/
import SevenFirst
import SevenSieve
namespace SevenPaths
open SevenFlags SevenFlagData SevenAchieve SevenFirst

def part (g : Labels) (m r : ℕ) : Labels :=
  (List.range 16).filterMap fun i =>
    if m.testBit i then some (if r.testBit i then neg g[i]! else g[i]!) else none

def sameSet (g h : Labels) := g.all h.contains && h.all g.contains
def aligns (p : ℕ) (g h : Labels) :=
  SevenSieve.permOK p && sameSet (g.map (SevenSieve.relabel p)) h

inductive Moves where
  | skip
  | leaf (p : ℕ)
  | fork (p : ℕ) (a b : Moves)

def tracks : Plan → Moves → Labels → Bool
  | .skip,.skip,_ => true
  | .terminal i,.leaf p,h => aligns p (listAt i) h
  | .split i u v a b,.fork p r s,h =>
    let g := listAt i
    aligns p (part g u 0) h && tracks a r (part g v 0) &&
                             tracks b s (part g v (v ^^^ u))
  | _,_,_ => false

def sequenceOK : List Plan → List Moves → List Labels → Bool
  | [],[],[] => true
  | p::ps,m::ms,g::gs => tracks p m g && sequenceOK ps ms gs
  | _,_,_ => false

def word (t : Counts) (s : ℕ) :=
  2^(t.1+t.2.1)-1 + 128*2^t.1*(2^(t.2.1+t.2.2)-1) + 16384*s

structure Alignment where
  pos : Moves
  neg : Moves
  leaves : List Moves

def follows (t : Counts) (c : ProofData) (a : Alignment) :=
  letters (word t 0) == t && letters (word t 1) == t &&
  tracks c.pos a.pos [0,word t 0] && tracks c.neg a.neg [0,word t 1] &&
  if available t then
    sequenceOK c.leaves a.leaves (kernels.map fun k => part (listAt c.i) full (full ^^^ k))
  else true

inductive Placed : Plan → Labels → Prop where
  | skip (g) : Placed .skip g
  | leaf (i p h) : aligns p (listAt i) h → Placed (.terminal i) h
  | fork {i u v a b h} (p) :
      aligns p (part (listAt i) u 0) h → Placed a (part (listAt i) v 0) →
      Placed b (part (listAt i) v (v ^^^ u)) → Placed (.split i u v a b) h

theorem place {plan : Plan} {moves : Moves} {g : Labels} (h : tracks plan moves g = true) :
    Placed plan g := by
  induction plan generalizing moves g with
  | skip => exact .skip _
  | terminal i =>
    cases moves with
    | leaf p => exact .leaf i p _ h
    | _ => contradiction
  | split i u v a b ha hb =>
    cases moves with
    | fork p r s =>
      simp only [tracks,Bool.and_eq_true] at h
      exact .fork p h.1.1 (ha h.1.2) (hb h.2)
    | _ => contradiction

theorem sequence {ps : List Plan} {ms : List Moves} {hs : List Labels}
    (h : sequenceOK ps ms hs = true) : List.Forall₂ Placed ps hs := by
  induction ps generalizing ms hs with
  | nil =>
    cases ms <;> cases hs <;> first | contradiction | exact .nil
  | cons p ps ih =>
    cases ms with
    | nil => cases hs <;> contradiction
    | cons m ms =>
      cases hs with
      | nil => contradiction
      | cons g gs =>
        rw [sequenceOK,Bool.and_eq_true] at h
        exact .cons (place h.1) (ih h.2)

def Fits (t : Counts) (c : ProofData) : Prop :=
  Placed c.pos [0,word t 0] ∧ Placed c.neg [0,word t 1] ∧
  (available t = true → List.Forall₂ Placed c.leaves
    (kernels.map fun k => part (listAt c.i) full (full ^^^ k)))

theorem compatible {t : Counts} {c : ProofData} {a : Alignment} (h : follows t c a = true) :
    Fits t c := by
  simp only [follows,Bool.and_eq_true] at h
  refine ⟨place h.1.1.2,place h.1.2,?_⟩
  intro r
  have u := h.2
  rw [if_pos r] at u
  exact sequence u

#print axioms compatible
end SevenPaths
