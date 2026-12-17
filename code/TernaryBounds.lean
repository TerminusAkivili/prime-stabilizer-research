import TernaryReward
import TernaryN1
import TernaryN2
import TernaryN3
import TernaryN4
import TernaryN5
import TernaryN6

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

open Data

def zeroRows (n : ℕ) : Fin 0 → V n := Fin.elim0

def schedules : ℕ → Pay
  | 4 => ⟨486,486,0,0,0⟩
  | 5 => ⟨2916,2916,0,0,0⟩
  | 6 => ⟨19926,19440,6804,3402,3402⟩
  | _ => Pay.zero

def feedback : ℕ → Pay
  | 4 => ⟨810,810,0,0,0⟩
  | 5 => ⟨4860,4860,0,0,0⟩
  | 6 => ⟨40338,40338,30618,30618,30618⟩
  | _ => Pay.zero

theorem roots (lo : 1≤n) (hi : n≤6) : ∃ v : Node, Verified n 0 v ∧
    v.fixed=schedules n ∧ score v.adaptive 0=feedback n := by
  interval_cases n
  · exact ⟨_,v1_0_0_ok,rfl,rfl⟩
  · exact ⟨_,v2_0_0_ok,rfl,rfl⟩
  · exact ⟨_,v3_0_0_ok,rfl,rfl⟩
  · exact ⟨_,v4_0_0_ok,rfl,rfl⟩
  · exact ⟨_,v5_0_0_ok,rfl,rfl⟩
  · exact ⟨_,v6_0_0_ok,rfl,rfl⟩

/-- Exact integer optima over all physical isotropic flags, including
directions absent from the representative sets. -/
theorem flags (lo : 1≤n) (hi : n≤6) (q : Aim) :
    (reward n q).fixed (n-1) (zeroRows n)=read q (schedules n) ∧
    (reward n q).adaptive (n-1) (zeroRows n) 0=read q (feedback n) := by
  obtain ⟨v,p,g,f⟩ := roots lo hi
  have h := full_flags hi v p q (show n=n-1+1 by omega)
  rw [show zeroRows n=v.f.H n 0 from Subsingleton.elim _ _,h.fixed,h.adaptive,g,promise,code_zero,f]
  exact ⟨rfl,rfl⟩

theorem no_others (lo : 1≤n) (hi : n≤6) :
    (reward n .other).adaptive (n-1) (zeroRows n) 0=0 := (flags lo hi .other).2

end

end Ternary
#print axioms Ternary.flags
#print axioms Ternary.no_others
