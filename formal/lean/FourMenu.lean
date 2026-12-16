import FourPart0
import FourPart1
import FourPart2
import FourPart3
import FourPart4
import FourPart5
import FourPart6
import FourPart7
namespace FourSearch
open StrangePlan StrangeSmall
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def menu : Nat → List Axis
  | 1 => [d0,d1,d2]
  | 2 => [d3,d4,d5,d6,d7,d8,d9,d10,d11,d12]
  | 3 => [d13,d14,d15,d16,d17,d18,d19,d20,d21,d22,d23,d24,d25,d26,d27,d28,d29,d30]
  | 4 => [d31,d32,d33,d34,d35,d36,d37,d38,d39,d40,d41,d42,d43,d44,d45,d46]
  | _ => []

theorem every (w : Nat) : (menu w).all (ok w) = true := by
  unfold menu
  split
  · simp only [List.all_cons,List.all_nil,check0,check1,check2,Bool.and_self]
  · simp only [List.all_cons,List.all_nil,check3,check4,check5,check6,check7,check8,check9,check10,check11,check12,Bool.and_self]
  · simp only [List.all_cons,List.all_nil,check13,check14,check15,check16,check17,check18,check19,check20,check21,check22,check23,check24,check25,check26,check27,check28,check29,check30,Bool.and_self]
  · simp only [List.all_cons,List.all_nil,check31,check32,check33,check34,check35,check36,check37,check38,check39,check40,check41,check42,check43,check44,check45,check46,Bool.and_self]
  · rfl
#print axioms every
end FourSearch
