/- Seven-site projections on arbitrary complex product inputs.
The amplitude definition applies each signed Pauli projector in sequence. -/
import SevenBits
import SevenLinear

namespace SevenCircuit
open SevenBits SevenGame SevenLinear Complex
noncomputable section

def spin (x y : ℂ) (w : ℕ) := x^(7-wt w)*y^(wt w)

def plus (g : Word) (v : ℕ → ℂ) (w : ℕ) := v w + g.phase w * v (w ^^^ g.x)

def projected (b : Bool) (x y : ℂ) (w : ℕ) : ℂ :=
  plus (fourth b) (plus (third b) (plus (second b) (plus first (spin x y)))) w / 16

def indicator (w j : ℕ) : ℤ := if wt w == j then 1 else 0
def liftPlus (g : Word) (f : ℕ → ℕ → ℤ) (w j : ℕ) :=
  g.add (fun u => f u j) w
def expand (f : ℕ → ℕ → ℤ) (x y : ℂ) (w : ℕ) :=
  column (fun j => (f w j : ℂ)) x y

theorem spin_expands (x y : ℂ) : spin x y = expand indicator x y := by
  funext w
  have h : wt w ≤ 7 := by
    unfold wt bit
    omega
  have u : wt w = 0 ∨ wt w = 1 ∨ wt w = 2 ∨ wt w = 3 ∨ wt w = 4 ∨
      wt w = 5 ∨ wt w = 6 ∨ wt w = 7 := by omega
  rcases u with e|e|e|e|e|e|e|e <;>
    norm_num [spin,expand,indicator,column,e] <;> ring_nf
  simp

theorem act_expands (g : Word) (f : ℕ → ℕ → ℤ) (x y : ℂ) :
    plus g (expand f x y) = expand (liftPlus g f) x y := by
  funext w
  simp only [plus, expand, column, liftPlus, Word.add, Word.on, Int.cast_add, Int.cast_mul]
  ring

theorem full_expansion (b : Bool) (x y : ℂ) (w : ℕ) :
    projected b x y w = expand (raw b) x y w / 16 := by
  rw [projected,spin_expands,act_expands,act_expands,act_expands,act_expands]
  rfl

theorem all_columns (b : Bool) : pattern b = true := by
  cases b
  · exact full_A.2.1
  · exact full_B.2.1

theorem entry (b : Bool) (x y : ℂ) (w : ℕ) (hw : w < 128) :
    projected b x y w = F x y * x * (raw b w 1 : ℂ) / 16 := by
  have k := List.all_eq_true.mp (all_columns b) w (List.mem_range.mpr hw)
  simp only [Bool.and_eq_true,beq_iff_eq] at k
  obtain ⟨⟨⟨⟨⟨⟨e0,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩,e7⟩ := k
  rw [full_expansion]
  simp only [expand,column,F,e0,e2,e3,e4,e5,e6,e7,Int.cast_zero,Int.cast_neg]
  ring

def gain (b : Bool) : ℝ := if b then 1 else 2

theorem mass_gram (b : Bool) :
    (∑ w ∈ Finset.range 128, ((raw b w 1 : ℤ) : ℝ)^2) = 256 * gain b := by
  simp_rw [← Int.cast_pow, ← Int.cast_sum]
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  change (mass b : ℝ) = _
  cases b
  · rw [full_A.2.2.1]
    norm_num [gain]
  · rw [full_B.2.2.1]
    norm_num [gain]

def probability (b : Bool) (x y : ℂ) :=
  ∑ w ∈ Finset.range 128, normSq (projected b x y w)

theorem prob (b : Bool) (x y : ℂ) :
    probability b x y = gain b * normSq x * factor x y := by
  calc
    _ = (normSq (F x y) * normSq x / 256) *
        ∑ w ∈ Finset.range 128, ((raw b w 1 : ℤ) : ℝ)^2 := by
      unfold probability
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [entry _ _ _ w (Finset.mem_range.mp hw),normSq_div,map_mul,map_mul,normSq_intCast]
      norm_num
      ring
    _ = _ := by
      rw [mass_gram]
      unfold F factor
      ring

theorem exchange (x y : ℂ) : factor y x = factor x y := by
  change normSq (F y x) = normSq (F x y)
  rw [show F y x = -F x y by unfold F; ring, normSq_neg]

def bothParities (b : Bool) (x y : ℂ) := probability b x y + probability b y x

theorem witness (x y : ℂ) (h : normSq x + normSq y = 1) :
    bothParities false x y = m3 x y / 3 ∧
    bothParities false x y + bothParities true x y = m3 x y / 2 := by
  have n : ∀ b, bothParities b x y = gain b * factor x y := by
    intro b
    rw [bothParities,prob,prob,exchange x y]
    linear_combination gain b * factor x y * h
  rw [n,n true,invariant _ _ h]
  norm_num [gain]
  constructor <;> ring

#print axioms witness
end
end SevenCircuit
