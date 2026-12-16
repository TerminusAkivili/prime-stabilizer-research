/- Recover the complex Born weight of every leaf, independently of
the finite game table. Earnings include every equatorial leaf. -/
import FourCatalog
import FourPredicate

namespace FourBorn
open FourSearch FourCatalog StrangePlan StrangeSmall StrangeComplex FourPredicate StrangeBorn
open scoped Classical
noncomputable section

def amplitudes (w : ℕ) (d : Axis) (s t : ℕ) (e : Axis) (r : ℕ) : Vec :=
  branchC 2 e r (branchC 3 d t (branchC 4 (first w) s (product 4)))

def leaf (w : ℕ) (d : Axis) (s t : ℕ) (e : Axis) (r : ℕ) : ℝ :=
  let v := amplitudes w d s t e r
  if equatorial v then energy v / (16*d.scale*e.scale) else 0

theorem scales (d : Axis) : d.scale = 1 ∨ d.scale = 3 ∨ d.scale = 9 := by
  unfold Axis.scale
  split
  · exact .inl rfl
  · split <;> decide

theorem exact_leaf (w : ℕ) (d : Axis) (s t : ℕ) (e : Axis) (r : ℕ) :
    leaf w d s t e r = (benefit w d s t e r : ℝ)/1296 := by
  have c : amplitudes w d s t e r = vec (lastKet w d s t e r) := by
    rw [amplitudes,lastKet,branch_commutes,branch_commutes,branch_commutes,initial]
  let v := lastKet w d s t e r
  change (if equatorial (amplitudes w d s t e r) then energy (amplitudes w d s t e r) /
    (16*d.scale*e.scale) else (0:ℝ)) =
    ((if tests v then intEnergy v * (81/(d.scale*e.scale)) else 0 : ℕ):ℝ)/1296
  rw [c,← tests_exact,← energy_exact]
  by_cases hv : tests v = true
  · change tests (lastKet w d s t e r) = true at hv
    unfold v
    rw [if_pos hv,if_pos hv,Nat.cast_mul]
    rcases scales d with a|a|a <;> rcases scales e with b|b|b <;>
      rw [a,b] <;> norm_num <;> ring
  · unfold v at *
    rw [if_neg hv,if_neg hv,Nat.cast_zero,zero_div]

def sum (f : ℕ → ℝ) : ℝ := f 0 + f 1 + f 2
def earned (w : ℕ) (d : ℕ → Axis) (e : ℕ → ℕ → Axis) :=
  sum fun s => sum fun t => sum (leaf w (d s) s t (e s t))
def scoreN (w : ℕ) (d : ℕ → Axis) (e : ℕ → ℕ → Axis) :=
  tri fun s => tri fun t => units w (d s) s t (e s t)

theorem exact_total (w : ℕ) (d : ℕ → Axis) (e : ℕ → ℕ → Axis) :
    earned w d e = (scoreN w d e : ℝ)/1296 := by
  simp only [earned,scoreN,sum,tri,units,exact_leaf,Nat.cast_add,add_div]

def adaptive : Set ℝ :=
  {x | ∃ (w : ℕ) (d : ℕ → Axis) (e : ℕ → ℕ → Axis),
    1 ≤ w ∧ w ≤ 4 ∧ (∀ s, s < 3 → d s ∈ choices w) ∧
    (∀ s, s < 3 → ∀ t, t < 3 → (e s t).valid 2) ∧ x = earned w d e}

def fixedSet : Set ℝ :=
  {x | ∃ (w : ℕ) (d e : Axis), 1 ≤ w ∧ w ≤ 4 ∧ d ∈ choices w ∧ e.valid 2 ∧
     x = earned w (fun _ => d) (fun _ _ => e)}

def sd (s : ℕ) : Axis := if s == 0 then ⟨21,1,0⟩ else ⟨0,21,1⟩
def se (s _ : ℕ) : Axis := if s == 0 then ⟨7,3,0⟩ else ⟨7,0,0⟩

set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem a_mass : scoreN 4 sd se = 810 := by decide +kernel
theorem f_mass : scoreN 4 (fun _ => sd 1) (fun _ _ => se 1 0) = 486 := by decide +kernel

theorem fixed_attains : (3/8:ℝ) ∈ fixedSet := by
  refine ⟨4,sd 1,se 1 0,by decide,by decide,by simp [sd,choices],by decide,?_⟩
  rw [exact_total,f_mass]
  norm_num

theorem adaptive_attains : (5/8:ℝ) ∈ adaptive := by
  refine ⟨4,sd,se,by decide,by decide,?_,?_,?_⟩
  · intro s _
    unfold sd
    split <;> simp [choices]
  · intro s _ t _
    unfold se
    split <;> decide
  · rw [exact_total,a_mass]
    norm_num

#print axioms exact_leaf
#print axioms adaptive_attains
#print axioms fixed_attains
end
end FourBorn
