/- Split the two-generator extension calculation by the first two
non-pivot column labels. This is independent of the witnesses. -/
import SevenHints
namespace SevenPairs
open SevenHints SevenSieve SevenFlags

def indices : List (ℕ × ℕ) := (List.range 16).flatMap fun a =>
  (List.range (16-a)).map fun b => (a,b+a)

def trials (a b : ℕ) : List Labels :=
  ((sorted 2 b 16).flatMap fun s => pairs a b s[0]! s[1]!).flatMap fun p =>
    (signs p.1).flatMap fun u =>
      (signs p.2).map fun v => extend (extend (span sixCore) u) v

def Covers (q : ℕ × ℕ) := ∀ g ∈ trials q.1 q.2, Good g

def CoversList (l : List (ℕ × ℕ)) : Prop := ∀ q ∈ l, Covers q

theorem add {a b : ℕ} {l : List (ℕ × ℕ)} {ws : List ℕ}
    (h : Trials (trials a b) ws = true) (r : CoversList l) : CoversList ((a,b)::l) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl|hq
  · exact covered h
  · exact r q hq

end SevenPairs
