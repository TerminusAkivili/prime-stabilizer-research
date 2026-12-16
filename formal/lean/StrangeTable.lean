/-
Unoptimized choice diagram of the reduced problem, one leaf coordinate per
Clifford orbit. The physical generation of its leaves and the symmetry
reduction are external. The five maxima are evaluated inside the kernel.
-/
import StrangeNodes

namespace StrangeTable
open StrangeGame StrangePlan
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

def fixed3 : Tree := t0
theorem fixed3_values : values fixed3 = [0, 0, 0, 0, 0] := by decide +kernel
theorem fixed3_optimal :
    IsGreatest (Chances 3 .flat fixed3) (0 / (6:ℝ)^3) ∧
    IsGreatest (Chances 3 .reflection fixed3) (0 / (6:ℝ)^3) ∧
    IsGreatest (Chances 3 .either fixed3) (0 / (6:ℝ)^3) ∧
    IsGreatest (Chances 3 .xi fixed3) (0 / (6:ℝ)^3) ∧
    IsGreatest (Chances 3 .conjugate fixed3) (0 / (6:ℝ)^3) := by
  exact_mod_cast five 3 fixed3 0 0 0 0 0 fixed3_values
#print axioms fixed3_optimal

def adaptive3 : Tree := t1
theorem adaptive3_values : values adaptive3 = [0, 0, 0, 0, 0] := by decide +kernel
theorem adaptive3_optimal :
    IsGreatest (Chances 3 .flat adaptive3) (0 / (6:ℝ)^3) ∧
    IsGreatest (Chances 3 .reflection adaptive3) (0 / (6:ℝ)^3) ∧
    IsGreatest (Chances 3 .either adaptive3) (0 / (6:ℝ)^3) ∧
    IsGreatest (Chances 3 .xi adaptive3) (0 / (6:ℝ)^3) ∧
    IsGreatest (Chances 3 .conjugate adaptive3) (0 / (6:ℝ)^3) := by
  exact_mod_cast five 3 adaptive3 0 0 0 0 0 adaptive3_values
#print axioms adaptive3_optimal

def fixed4 : Tree := t1874
theorem fixed4_values : values fixed4 = [486, 486, 0, 0, 0] := by decide +kernel
theorem fixed4_optimal :
    IsGreatest (Chances 4 .flat fixed4) (486 / (6:ℝ)^4) ∧
    IsGreatest (Chances 4 .reflection fixed4) (486 / (6:ℝ)^4) ∧
    IsGreatest (Chances 4 .either fixed4) (0 / (6:ℝ)^4) ∧
    IsGreatest (Chances 4 .xi fixed4) (0 / (6:ℝ)^4) ∧
    IsGreatest (Chances 4 .conjugate fixed4) (0 / (6:ℝ)^4) := by
  exact_mod_cast five 4 fixed4 486 486 0 0 0 fixed4_values
#print axioms fixed4_optimal

def adaptive4 : Tree := t1875
theorem adaptive4_values : values adaptive4 = [810, 810, 0, 0, 0] := by decide +kernel
theorem adaptive4_optimal :
    IsGreatest (Chances 4 .flat adaptive4) (810 / (6:ℝ)^4) ∧
    IsGreatest (Chances 4 .reflection adaptive4) (810 / (6:ℝ)^4) ∧
    IsGreatest (Chances 4 .either adaptive4) (0 / (6:ℝ)^4) ∧
    IsGreatest (Chances 4 .xi adaptive4) (0 / (6:ℝ)^4) ∧
    IsGreatest (Chances 4 .conjugate adaptive4) (0 / (6:ℝ)^4) := by
  exact_mod_cast five 4 adaptive4 810 810 0 0 0 adaptive4_values
#print axioms adaptive4_optimal

def fixed5 : Tree := t1947
theorem fixed5_values : values fixed5 = [2916, 2916, 0, 0, 0] := by decide +kernel
theorem fixed5_optimal :
    IsGreatest (Chances 5 .flat fixed5) (2916 / (6:ℝ)^5) ∧
    IsGreatest (Chances 5 .reflection fixed5) (2916 / (6:ℝ)^5) ∧
    IsGreatest (Chances 5 .either fixed5) (0 / (6:ℝ)^5) ∧
    IsGreatest (Chances 5 .xi fixed5) (0 / (6:ℝ)^5) ∧
    IsGreatest (Chances 5 .conjugate fixed5) (0 / (6:ℝ)^5) := by
  exact_mod_cast five 5 fixed5 2916 2916 0 0 0 fixed5_values
#print axioms fixed5_optimal

def adaptive5 : Tree := t1948
theorem adaptive5_values : values adaptive5 = [4860, 4860, 0, 0, 0] := by decide +kernel
theorem adaptive5_optimal :
    IsGreatest (Chances 5 .flat adaptive5) (4860 / (6:ℝ)^5) ∧
    IsGreatest (Chances 5 .reflection adaptive5) (4860 / (6:ℝ)^5) ∧
    IsGreatest (Chances 5 .either adaptive5) (0 / (6:ℝ)^5) ∧
    IsGreatest (Chances 5 .xi adaptive5) (0 / (6:ℝ)^5) ∧
    IsGreatest (Chances 5 .conjugate adaptive5) (0 / (6:ℝ)^5) := by
  exact_mod_cast five 5 adaptive5 4860 4860 0 0 0 adaptive5_values
#print axioms adaptive5_optimal

def fixed6 : Tree := t4299
theorem fixed6_values : values fixed6 = [19926, 19440, 6804, 3402, 3402] := by decide +kernel
theorem fixed6_optimal :
    IsGreatest (Chances 6 .flat fixed6) (19926 / (6:ℝ)^6) ∧
    IsGreatest (Chances 6 .reflection fixed6) (19440 / (6:ℝ)^6) ∧
    IsGreatest (Chances 6 .either fixed6) (6804 / (6:ℝ)^6) ∧
    IsGreatest (Chances 6 .xi fixed6) (3402 / (6:ℝ)^6) ∧
    IsGreatest (Chances 6 .conjugate fixed6) (3402 / (6:ℝ)^6) := by
  exact_mod_cast five 6 fixed6 19926 19440 6804 3402 3402 fixed6_values
#print axioms fixed6_optimal

def adaptive6 : Tree := t4300
theorem adaptive6_values : values adaptive6 = [40338, 40338, 30618, 30618, 30618] := by decide +kernel
theorem adaptive6_optimal :
    IsGreatest (Chances 6 .flat adaptive6) (40338 / (6:ℝ)^6) ∧
    IsGreatest (Chances 6 .reflection adaptive6) (40338 / (6:ℝ)^6) ∧
    IsGreatest (Chances 6 .either adaptive6) (30618 / (6:ℝ)^6) ∧
    IsGreatest (Chances 6 .xi adaptive6) (30618 / (6:ℝ)^6) ∧
    IsGreatest (Chances 6 .conjugate adaptive6) (30618 / (6:ℝ)^6) := by
  exact_mod_cast five 6 adaptive6 40338 40338 30618 30618 30618 adaptive6_values
#print axioms adaptive6_optimal

theorem first_weight_1 : values t4277 = [17496, 17496, 0, 0, 0] ∧ values t4279 = [29160, 29160, 0, 0, 0] := by decide +kernel
theorem first_weight_2 : values t4280 = [19926, 19440, 6804, 3402, 3402] ∧ values t4283 = [37746, 36936, 13608, 13608, 13608] := by decide +kernel
theorem first_weight_3 : values t4284 = [19926, 17496, 6804, 3402, 3402] ∧ values t4286 = [39852, 39852, 22680, 22680, 22680] := by decide +kernel
theorem first_weight_4 : values t4287 = [19926, 19440, 6804, 3402, 3402] ∧ values t4290 = [39852, 39852, 30618, 28350, 28350] := by decide +kernel
theorem first_weight_5 : values t4291 = [19926, 19440, 6804, 3402, 3402] ∧ values t4294 = [39852, 39852, 30618, 28350, 28350] := by decide +kernel
theorem first_weight_6 : values t4295 = [19926, 19440, 6804, 3402, 3402] ∧ values t4298 = [40338, 40338, 30618, 30618, 30618] := by decide +kernel
end StrangeTable
