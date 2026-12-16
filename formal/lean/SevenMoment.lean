/- A finite cross-check of the fast Krawtchouk expression against all
two-column matrix elements of each signed Pauli word. -/
import SevenSieve
namespace SevenMoment
open SevenSieve SevenFlags

def agrees (g : ℕ) := decide (gram [g] = moment g)
def row (z : ℕ) := (List.range 128).all fun x => agrees (128*z+x)

theorem full {z : ℕ} (h : (List.range 256).all row = true) (hz : z < 32768) :
    gram [z] = moment z := by
  have r := List.all_eq_true.mp h (z/128) (List.mem_range.mpr (by omega))
  have k := List.all_eq_true.mp r (z%128) (List.mem_range.mpr (by omega))
  simp only [agrees,decide_eq_true_eq] at k
  rw [show 128*(z/128)+z%128=z by omega] at k
  exact k

theorem gram_eq {g : Labels} (h : (List.range 256).all row = true)
    (u : ∀ x ∈ g, x < 32768) : gram g = fastGram g := by
  unfold gram fastGram
  refine congrArg sumM (List.map_congr_left ?_)
  intro x hx
  have plus0 (m : SevenGame.M) : m.plus (.scalar 0) = m := by
    cases m
    simp [SevenGame.M.plus,SevenGame.M.scalar]
  exact (plus0 _).symm.trans (full h (u x hx))

end SevenMoment
