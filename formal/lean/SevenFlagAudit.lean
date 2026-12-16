/- Recompute every restriction and signed sibling of the 30 charts. -/
import SevenFlagData
namespace SevenFlagAudit
open SevenFlags SevenFlagData SevenGame
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem headstep {g : Labels} {gs : List Labels}
    (h : checkRow table g = true) (k : gs.all (checkRow table) = true) :
    (g :: gs).all (checkRow table) = true := by rw [List.all_cons,h,k]; rfl

theorem valid0 : checkRow table g0 = true := by decide +kernel
theorem valid1 : checkRow table g1 = true := by decide +kernel
theorem valid2 : checkRow table g2 = true := by decide +kernel
theorem valid3 : checkRow table g3 = true := by decide +kernel
theorem valid4 : checkRow table g4 = true := by decide +kernel
theorem valid5 : checkRow table g5 = true := by decide +kernel
theorem valid6 : checkRow table g6 = true := by decide +kernel
theorem valid7 : checkRow table g7 = true := by decide +kernel
theorem valid8 : checkRow table g8 = true := by decide +kernel
theorem valid9 : checkRow table g9 = true := by decide +kernel
theorem valid10 : checkRow table g10 = true := by decide +kernel
theorem valid11 : checkRow table g11 = true := by decide +kernel
theorem valid12 : checkRow table g12 = true := by decide +kernel
theorem valid13 : checkRow table g13 = true := by decide +kernel
theorem valid14 : checkRow table g14 = true := by decide +kernel
theorem valid15 : checkRow table g15 = true := by decide +kernel
theorem valid16 : checkRow table g16 = true := by decide +kernel
theorem valid17 : checkRow table g17 = true := by decide +kernel
theorem valid18 : checkRow table g18 = true := by decide +kernel
theorem valid19 : checkRow table g19 = true := by decide +kernel
theorem valid20 : checkRow table g20 = true := by decide +kernel
theorem valid21 : checkRow table g21 = true := by decide +kernel
theorem valid22 : checkRow table g22 = true := by decide +kernel
theorem valid23 : checkRow table g23 = true := by decide +kernel
theorem valid24 : checkRow table g24 = true := by decide +kernel
theorem valid25 : checkRow table g25 = true := by decide +kernel
theorem valid26 : checkRow table g26 = true := by decide +kernel
theorem valid27 : checkRow table g27 = true := by decide +kernel
theorem valid28 : checkRow table g28 = true := by decide +kernel
theorem valid29 : checkRow table g29 = true := by decide +kernel
theorem all_valid : groups.all (checkRow table) = true := by
  unfold groups
  refine headstep valid0 ?_
  refine headstep valid1 ?_
  refine headstep valid2 ?_
  refine headstep valid3 ?_
  refine headstep valid4 ?_
  refine headstep valid5 ?_
  refine headstep valid6 ?_
  refine headstep valid7 ?_
  refine headstep valid8 ?_
  refine headstep valid9 ?_
  refine headstep valid10 ?_
  refine headstep valid11 ?_
  refine headstep valid12 ?_
  refine headstep valid13 ?_
  refine headstep valid14 ?_
  refine headstep valid15 ?_
  refine headstep valid16 ?_
  refine headstep valid17 ?_
  refine headstep valid18 ?_
  refine headstep valid19 ?_
  refine headstep valid20 ?_
  refine headstep valid21 ?_
  refine headstep valid22 ?_
  refine headstep valid23 ?_
  refine headstep valid24 ?_
  refine headstep valid25 ?_
  refine headstep valid26 ?_
  refine headstep valid27 ?_
  refine headstep valid28 ?_
  refine headstep valid29 ?_
  rfl

theorem root : potential table 1 = M.scalar 48 := by decide +kernel

theorem upper (x y : ℂ) (h : Complex.normSq x + Complex.normSq y = 1) :
    (∀ p, SevenFlags.Run groups x y 1 p → factor x y * p / 16 ≤ m3 x y / 2) ∧
    (∀ g ∈ groups, ∀ p, Fixed groups x y (fixedKeys g) p →
      factor x y * p / 16 ≤ m3 x y / 3) :=
  two_bounds all_valid root x y h

#print axioms upper
end SevenFlagAudit
