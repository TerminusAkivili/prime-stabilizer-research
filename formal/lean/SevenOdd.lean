/- Multiplication on the three pure axes in the packed Pauli convention. -/
import SevenSieve

namespace SevenOdd
open SevenBits SevenFlags SevenSieve
set_option maxHeartbeats 0
set_option maxRecDepth 150000

def axes := [1,128,129]
def odd := (List.range 128).filter fun x => wt x % 2 == 1
def negWord (a x : ℕ) := 16384+a*x

def check (a x y : ℕ) : Bool :=
  let z := x ^^^ y
  z < 128 && wt z % 2 == 0 && mul (negWord a x) (a*y) == negWord a z

def checked (a : ℕ) := odd.all (fun x => odd.all fun y => check a x y)

theorem axisX : checked 1 = true := by decide +kernel
theorem axisZ : checked 128 = true := by decide +kernel
theorem axisY : checked 129 = true := by decide +kernel

theorem combine {a x y : ℕ} (ha : a ∈ axes) (hx : x < 128) (hy : y < 128)
    (ox : wt x % 2 = 1) (oy : wt y % 2 = 1) :
    (x ^^^ y) < 128 ∧ wt (x ^^^ y) % 2 = 0 ∧
    mul (negWord a x) (a*y) = negWord a (x ^^^ y) := by
  have t : checked a = true := by
    simp [axes] at ha
    rcases ha with rfl|rfl|rfl
    · exact axisX
    · exact axisZ
    · exact axisY
  have u : x ∈ odd := by simp [odd,hx,ox]
  have v : y ∈ odd := by simp [odd,hy,oy]
  have e := List.all_eq_true.mp (List.all_eq_true.mp (show odd.all _ = true from t) _ u) _ v
  simpa only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] using e

theorem consistent {a : ℕ} (ha : a < 128) (he : wt a % 2 = 0)
    (hc : mul (negWord 1 a) (negWord 128 a) ≠ 129*a) : wt a % 4 = 2 := by
  have t : (List.range 128).all (fun a => decide
      (wt a % 2 = 0 → mul (negWord 1 a) (negWord 128 a) ≠ 129*a → wt a % 4 = 2)) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at t
  exact t a ha he hc

#print axioms combine
end SevenOdd
