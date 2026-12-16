/- The complex-amplitude witnesses attain the same rational numbers as
the independently defined finite decision games. This equality of values
does not assume completeness of the physical reduction. -/
import StrangeBorn
import StrangeTable
import StrangeWitness4
import StrangeWitness5
import StrangeWitness6

namespace StrangeMatch
open StrangePlan StrangeGame StrangeTable StrangeComplex StrangeBorn

def Attained (fix : Bool) (n : ℕ) (g : Goal) (p : Plan) (z : ℝ) : Prop :=
  (fix = true → ∃ ds, fixed p ds = true) ∧ Realizes g p n (2^n) (product n) z

set_option maxHeartbeats 1000000

theorem flat_fixed_4 :
    Attained true 4 .flat StrangeWitness4.reflection_fixed (3/8) ∧
    IsGreatest (Chances 4 .flat fixed4) (3/8) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact fun _ => ⟨_,StrangeWitness4.reflection_fixed_schedule⟩
  · convert (reflect_flat (certify StrangeWitness4.reflection_fixed_mass)) using 1
    norm_num
  · convert fixed4_optimal.1 using 1
    norm_num
#print axioms flat_fixed_4

theorem reflection_fixed_4 :
    Attained true 4 .reflection StrangeWitness4.reflection_fixed (3/8) ∧
    IsGreatest (Chances 4 .reflection fixed4) (3/8) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact fun _ => ⟨_,StrangeWitness4.reflection_fixed_schedule⟩
  · convert (certify StrangeWitness4.reflection_fixed_mass) using 1
    norm_num
  · convert fixed4_optimal.2.1 using 1
    norm_num
#print axioms reflection_fixed_4

theorem flat_adaptive_4 :
    Attained false 4 .flat StrangeWitness4.reflection_adaptive (5/8) ∧
    IsGreatest (Chances 4 .flat adaptive4) (5/8) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h; contradiction
  · convert (reflect_flat (certify StrangeWitness4.reflection_adaptive_mass)) using 1
    norm_num
  · convert adaptive4_optimal.1 using 1
    norm_num
#print axioms flat_adaptive_4

theorem reflection_adaptive_4 :
    Attained false 4 .reflection StrangeWitness4.reflection_adaptive (5/8) ∧
    IsGreatest (Chances 4 .reflection adaptive4) (5/8) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h; contradiction
  · convert (certify StrangeWitness4.reflection_adaptive_mass) using 1
    norm_num
  · convert adaptive4_optimal.2.1 using 1
    norm_num
#print axioms reflection_adaptive_4

theorem flat_fixed_5 :
    Attained true 5 .flat StrangeWitness5.reflection_fixed (3/8) ∧
    IsGreatest (Chances 5 .flat fixed5) (3/8) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact fun _ => ⟨_,StrangeWitness5.reflection_fixed_schedule⟩
  · convert (reflect_flat (certify StrangeWitness5.reflection_fixed_mass)) using 1
    norm_num
  · convert fixed5_optimal.1 using 1
    norm_num
#print axioms flat_fixed_5

theorem reflection_fixed_5 :
    Attained true 5 .reflection StrangeWitness5.reflection_fixed (3/8) ∧
    IsGreatest (Chances 5 .reflection fixed5) (3/8) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact fun _ => ⟨_,StrangeWitness5.reflection_fixed_schedule⟩
  · convert (certify StrangeWitness5.reflection_fixed_mass) using 1
    norm_num
  · convert fixed5_optimal.2.1 using 1
    norm_num
#print axioms reflection_fixed_5

theorem flat_adaptive_5 :
    Attained false 5 .flat StrangeWitness5.reflection_adaptive (5/8) ∧
    IsGreatest (Chances 5 .flat adaptive5) (5/8) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h; contradiction
  · convert (reflect_flat (certify StrangeWitness5.reflection_adaptive_mass)) using 1
    norm_num
  · convert adaptive5_optimal.1 using 1
    norm_num
#print axioms flat_adaptive_5

theorem reflection_adaptive_5 :
    Attained false 5 .reflection StrangeWitness5.reflection_adaptive (5/8) ∧
    IsGreatest (Chances 5 .reflection adaptive5) (5/8) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h; contradiction
  · convert (certify StrangeWitness5.reflection_adaptive_mass) using 1
    norm_num
  · convert adaptive5_optimal.2.1 using 1
    norm_num
#print axioms reflection_adaptive_5

theorem flat_fixed_6 :
    Attained true 6 .flat StrangeWitness6.flat_fixed (41/96) ∧
    IsGreatest (Chances 6 .flat fixed6) (41/96) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact fun _ => ⟨_,StrangeWitness6.flat_fixed_schedule⟩
  · convert (certify StrangeWitness6.flat_fixed_mass) using 1
    norm_num
  · convert fixed6_optimal.1 using 1
    norm_num
#print axioms flat_fixed_6

theorem reflection_fixed_6 :
    Attained true 6 .reflection StrangeWitness6.reflection_fixed (5/12) ∧
    IsGreatest (Chances 6 .reflection fixed6) (5/12) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact fun _ => ⟨_,StrangeWitness6.reflection_fixed_schedule⟩
  · convert (certify StrangeWitness6.reflection_fixed_mass) using 1
    norm_num
  · convert fixed6_optimal.2.1 using 1
    norm_num
#print axioms reflection_fixed_6

theorem either_fixed_6 :
    Attained true 6 .either StrangeWitness6.either_fixed (7/48) ∧
    IsGreatest (Chances 6 .either fixed6) (7/48) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact fun _ => ⟨_,StrangeWitness6.either_fixed_schedule⟩
  · convert (certify StrangeWitness6.either_fixed_mass) using 1
    norm_num
  · convert fixed6_optimal.2.2.1 using 1
    norm_num
#print axioms either_fixed_6

theorem xi_fixed_6 :
    Attained true 6 .xi StrangeWitness6.xi_fixed (7/96) ∧
    IsGreatest (Chances 6 .xi fixed6) (7/96) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact fun _ => ⟨_,StrangeWitness6.xi_fixed_schedule⟩
  · convert (certify StrangeWitness6.xi_fixed_mass) using 1
    norm_num
  · convert fixed6_optimal.2.2.2.1 using 1
    norm_num
#print axioms xi_fixed_6

theorem conjugate_fixed_6 :
    Attained true 6 .conjugate StrangeWitness6.conjugate_fixed (7/96) ∧
    IsGreatest (Chances 6 .conjugate fixed6) (7/96) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact fun _ => ⟨_,StrangeWitness6.conjugate_fixed_schedule⟩
  · convert (certify StrangeWitness6.conjugate_fixed_mass) using 1
    norm_num
  · convert fixed6_optimal.2.2.2.2 using 1
    norm_num
#print axioms conjugate_fixed_6

theorem flat_adaptive_6 :
    Attained false 6 .flat StrangeWitness6.reflection_adaptive (83/96) ∧
    IsGreatest (Chances 6 .flat adaptive6) (83/96) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h; contradiction
  · convert (reflect_flat (certify StrangeWitness6.reflection_adaptive_mass)) using 1
    norm_num
  · convert adaptive6_optimal.1 using 1
    norm_num
#print axioms flat_adaptive_6

theorem reflection_adaptive_6 :
    Attained false 6 .reflection StrangeWitness6.reflection_adaptive (83/96) ∧
    IsGreatest (Chances 6 .reflection adaptive6) (83/96) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h; contradiction
  · convert (certify StrangeWitness6.reflection_adaptive_mass) using 1
    norm_num
  · convert adaptive6_optimal.2.1 using 1
    norm_num
#print axioms reflection_adaptive_6

theorem either_adaptive_6 :
    Attained false 6 .either StrangeWitness6.either_adaptive (21/32) ∧
    IsGreatest (Chances 6 .either adaptive6) (21/32) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h; contradiction
  · convert (certify StrangeWitness6.either_adaptive_mass) using 1
    norm_num
  · convert adaptive6_optimal.2.2.1 using 1
    norm_num
#print axioms either_adaptive_6

theorem xi_adaptive_6 :
    Attained false 6 .xi StrangeWitness6.xi_adaptive (21/32) ∧
    IsGreatest (Chances 6 .xi adaptive6) (21/32) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h; contradiction
  · convert (certify StrangeWitness6.xi_adaptive_mass) using 1
    norm_num
  · convert adaptive6_optimal.2.2.2.1 using 1
    norm_num
#print axioms xi_adaptive_6

theorem conjugate_adaptive_6 :
    Attained false 6 .conjugate StrangeWitness6.conjugate_adaptive (21/32) ∧
    IsGreatest (Chances 6 .conjugate adaptive6) (21/32) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h; contradiction
  · convert (certify StrangeWitness6.conjugate_adaptive_mass) using 1
    norm_num
  · convert adaptive6_optimal.2.2.2.2 using 1
    norm_num
#print axioms conjugate_adaptive_6

end StrangeMatch
