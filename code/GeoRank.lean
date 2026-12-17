import GeoCount
import GeoBlock
open Finset Real
open scoped Classical Matrix
namespace Planar.Geometry
noncomputable section
variable {L X Y : Type} [AddCommGroup L] [AddCommGroup X] [AddCommGroup Y]
  (a : L →+ X) (b : L →+ Y)

variable [Fintype L] [Fintype X] [Fintype Y]

def logRank : ℝ := log ((flat a b).rank:ℝ)

theorem logRank_eq (inj : Function.Injective (fun i => (a i,b i))) :
    logRank a b = cutLog a b := by
  have ka : (univ.image a).card ≠ 0 := (card_pos.mpr (univ_nonempty.image a)).ne'
  have kb : (univ.image b).card ≠ 0 := (card_pos.mpr (univ_nonempty.image b)).ne'
  have e := congrArg (fun k : ℕ => log (k:ℝ)) (pieces_count a b inj)
  simp only [Nat.cast_mul] at e
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at e
  rw [logRank,flattening_rank,cutLog,projLog,projLog,dim]
  exact eq_sub_of_add_eq e

end
end Planar.Geometry
#print axioms Planar.Geometry.logRank_eq
