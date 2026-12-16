/- A universal decoded leaf vanishes on the six stabilizer rays.
The physical hypothesis used here is preservation of a Pauli eigenline
(or the zero outcome) on stabilizer inputs. The output coordinates
are binary strings with 0 <= w < 8. -/
import SevenInterpolation
import SevenGram
namespace SevenUniversal
open SevenBits SevenGame SevenLinear SevenGram Complex
noncomputable section

def shiftBy (q w : ℕ) := w ^^^ (q%8)
def signAt (q w : ℕ) := pm (wt (w &&& (q/8)))
def ratio (q w : ℕ) := signAt q w * cczSign w * cczSign (shiftBy q w)

set_option maxHeartbeats 1000000
theorem differs {q : ℕ} (hn : q ≠ 0) (hu : q < 64) :
    ∃ w < 8, ratio q w ≠ ratio q 0 := by
  have e : (List.range 64).all (fun q => q == 0 ||
      (List.range 8).any fun w => ratio q w != ratio q 0) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,Bool.or_eq_true,List.any_eq_true,beq_iff_eq,
    bne_iff_ne] at e
  exact (e q hu).resolve_left hn

theorem sign_sq (w : ℕ) : (cczSign w:ℂ) * (cczSign w:ℂ) = 1 := by
  unfold cczSign pm
  split <;> norm_num

def eigen (v : ℕ → ℂ) :=
  ∃ q : ℕ, q ≠ 0 ∧ q < 64 ∧ ∃ z : ℂ, ∀ w < 8,
    (signAt q w : ℂ) * v w = z * v (shiftBy q w)

theorem excludes (c : ℂ) (f : ℕ → ℂ)
    (h : ∀ w < 8, f w = cczSign w * c) (e : eigen f) : c = 0 := by
  obtain ⟨q,hn,hu,z,k⟩ := e
  obtain ⟨w,hw,bad⟩ := differs hn hu
  have r (i : ℕ) (hi : i < 8) : (ratio q i:ℂ)*c = z*c := by
    have hs : shiftBy q i < 8 := Nat.xor_lt_two_pow (n := 3) hi (Nat.mod_lt _ (by decide))
    have t := k i hi
    rw [h i hi,h _ hs] at t
    rw [ratio,Int.cast_mul,Int.cast_mul]
    linear_combination (cczSign (shiftBy q i):ℂ)*t + z*c*sign_sq (shiftBy q i)
  by_contra hc
  exact bad (Int.cast_injective (α := ℂ) (mul_right_cancel₀ hc
     ((r w hw).trans (r 0 (by decide)).symm)))

abbrev Coeff := ℕ → ℕ → ℂ

def universal (c : Coeff) := ∀ z, F 1 z ≠ 0 → ∀ w < 8,
    column (c w) 1 z = cczSign w * column (c 0) 1 z

def preserves (c : Coeff) := ∀ x y, F x y = 0 → eigen (fun w => column (c w) x y)

theorem all_ratios {c : Coeff} (u : universal c) (x y : ℂ) (w : ℕ) (hw : w < 8) :
    column (c w) x y = cczSign w * column (c 0) x y :=
  SevenInterpolation.extend _ _ _ (fun r hr => u r hr w hw) x y

theorem annihilate {c : Coeff} (u : universal c) (p : preserves c)
    (x y : ℂ) (e : F x y = 0) (w : ℕ) (hw : w < 8) : column (c w) x y = 0 := by
  have k := excludes _ _ (all_ratios u x y) (p x y e)
  rw [all_ratios u _ _ _ hw,k,mul_zero]

theorem six_zero {c : Coeff} (u : universal c) (p : preserves c) (w : ℕ) (hw : w < 8) :
    six (c w) := by
  unfold six
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply annihilate u p _ _ _ w hw <;> rw [F_zero] <;> simp

theorem necessary {c : Coeff} {m : M} (u : universal c) (p : preserves c)
    (g : gram (Finset.range 8) c m) {a b : ℂ}
    (hn : (∑ w ∈ Finset.range 8, normSq (column (c w) a b)) ≠ 0) :
    SevenSieve.rankOne m = true ∧
    ∀ w < 8, ∀ x y, column (c w) x y = F x y * (x*c w 1 + y*c w 2) := by
  have r : ∀ z, on_line (Finset.range 8) c (fun w => (cczSign w:ℂ)) z := by
    intro z
    refine ⟨column (c 0) 1 z,?_⟩
    intro w hw
    rw [all_ratios u 1 z w (Finset.mem_range.mp hw),mul_comm]
  exact ⟨rank (fun w hw => six_zero u p w (Finset.mem_range.mp hw)) (r 2) (r 3) g hn,
          fun w hw => factorization (six_zero u p w hw)⟩

#print axioms necessary
end
end SevenUniversal
