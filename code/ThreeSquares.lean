import Denominator
import Mathlib.Tactic.IntervalCases

namespace Deterministic

theorem residue (x : ℤ) :
    (x%2=0 ∧ (x^2%8=0 ∨ x^2%8=4)) ∨ (x%2=1 ∧ x^2%8=1) := by
  rw [sq,Int.mul_emod,show x%2=x%8%2 by omega]
  generalize hr : x%8 = r
  have a : 0 ≤ r := by omega
  have b : r < 8 := by omega
  interval_cases r <;> norm_num

theorem descent (d : ℤ) (hd : d%8=7) (n : ℕ) (hn : 0<n)
    (x y z : ℤ) (eq : x^2+y^2+z^2=d*(n:ℤ)^2) : False := by
  induction n using Nat.strong_induction_on generalizing x y z with
  | h n ih =>
    have r : (x^2+y^2+z^2)%8=(7*((n:ℤ)^2%8))%8 := by rw [eq,Int.mul_emod,hd]
    have hh : n%2=0 ∧ x%2=0 ∧ y%2=0 ∧ z%2=0 := by
      have a := residue x
      have b := residue y
      have c := residue z
      have k := residue n
      omega
    obtain ⟨m,hm⟩ := Nat.dvd_of_mod_eq_zero hh.1
    obtain ⟨a,ha⟩ := Int.dvd_of_emod_eq_zero hh.2.1
    obtain ⟨b,hb⟩ := Int.dvd_of_emod_eq_zero hh.2.2.1
    obtain ⟨c,hc⟩ := Int.dvd_of_emod_eq_zero hh.2.2.2
    apply ih m (by omega) (by omega) a b c
    rw [ha,hb,hc,hm,Nat.cast_mul,Nat.cast_ofNat] at eq
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination eq

theorem obstruction (d : ℤ) (hd : d%8=7) (x y z : ℚ) :
    x^2+y^2+z^2 ≠ (d:ℚ) := by
  intro h
  have a (r : ℚ) : r*r.den = r.num :=
    (eq_div_iff (by exact_mod_cast r.den_ne_zero : (r.den:ℚ) ≠ 0)).mp r.num_div_den.symm
  let m := x.den*y.den*z.den
  let X := x.num*(y.den:ℤ)*z.den
  let Y := y.num*(x.den:ℤ)*z.den
  let Z := z.num*(x.den:ℤ)*y.den
  have ex : (X:ℚ) = x*m := by dsimp [X,m]; push_cast; rw [← a x]; ring
  have ey : (Y:ℚ) = y*m := by dsimp [Y,m]; push_cast; rw [← a y]; ring
  have ez : (Z:ℚ) = z*m := by dsimp [Z,m]; push_cast; rw [← a z]; ring
  have r : (X:ℚ)^2+(Y:ℚ)^2+(Z:ℚ)^2=(d:ℚ)*(m:ℚ)^2 := by
    rw [ex,ey,ez,← h]
    ring
  exact descent d hd m (by dsimp [m]; positivity) X Y Z (by exact_mod_cast r)

end Deterministic
#print axioms Deterministic.obstruction
