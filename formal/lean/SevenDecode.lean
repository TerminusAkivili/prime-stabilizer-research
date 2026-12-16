/- From the four raw Pauli projections to CCZ amplitudes for each pivot result. -/
import SevenCircuit
namespace SevenDecode
open SevenCircuit SevenBits SevenLinear SevenGame Complex
noncomputable section

def positive : Word := ⟨0,127,1⟩

theorem flip_first (x y : ℂ) (w : ℕ) (hw : w < 128) :
    plus positive (spin x y) (w ^^^ 127) = plus first (spin y x) w := by
  have t : (List.range 128).all (fun k =>
      ((7-wt (k ^^^ 127)) == wt k) && (wt (k ^^^ 127) == 7-wt k) &&
      (positive.phase (k ^^^ 127) == first.phase k)) = true := by decide +kernel
  have k := List.all_eq_true.mp t w (List.mem_range.mpr hw)
  simp only [Bool.and_eq_true,beq_iff_eq] at k
  have a : spin x y (w ^^^ 127) = spin y x w := by
    rw [spin,spin,k.1.1,k.1.2,mul_comm]
  change spin x y (w ^^^ 127) + (positive.phase (w ^^^ 127) : ℂ) *
    spin x y ((w ^^^ 127) ^^^ 0) =
    spin y x w + (first.phase w : ℂ) * spin y x (w ^^^ 0)
  simp only [Nat.xor_zero, a, k.2]

/-- The coordinate and sign of the product of the two chosen shifts. -/
def sample (b : Bool) (p w : ℕ) :=
  let h := if useSecond b p == 1 then w ^^^ (second b).x else w
  if useFourth b p == 1 then h ^^^ (fourth b).x else h

def sign (b : Bool) (p w : ℕ) : ℤ :=
  let h := if useSecond b p == 1 then w ^^^ (second b).x else w
  (if useSecond b p == 1 then (second b).phase w else 1) *
  (if useFourth b p == 1 then (fourth b).phase h else 1)

def restore (b : Bool) (p : ℕ) (v : ℕ → ℂ) (w : ℕ) : ℂ :=
  sign b p w * v (sample b p w)

theorem restore_raw (b : Bool) (p w : ℕ) :
    corrected b p w = sign b p w * raw b (sample b p w) 1 := by
  by_cases hs : useSecond b p == 1 <;> by_cases ht : useFourth b p == 1 <;>
    simp [corrected,sign,sample,hs,ht,Word.on,mul_assoc]

set_option maxHeartbeats 0 in
theorem sample_bound (b : Bool) (p w : ℕ) (hp : p < 4) (hw : w ∈ zeroWords b) :
    sample b p w < 128 ∧ piv b (sample b p w) = p := by
  have c : [false,true].all (fun a => (List.range 4).all fun t =>
      (zeroWords a).all fun z =>
        decide (sample a t z < 128 ∧ piv a (sample a t z) = t)) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at c
  exact c b (by cases b <;> simp) p hp w hw

theorem all_ok (b : Bool) : allPivots b = true := by
  cases b
  · exact full_A.2.2.2.2.1
  · exact full_B.2.2.2.2.1

theorem restore_entry (b : Bool) (p : ℕ) (x y : ℂ) (w : ℕ) (hp : p < 4)
    (hw : w ∈ zeroWords b) :
    restore b p (projected b x y) w = F x y * x / 16 * (raw b w 1 : ℂ) := by
  have c := all_ok b
  simp only [allPivots,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at c
  rw [restore, entry _ _ _ _ (sample_bound b p w hp hw).1, ← (c p hp w hw).2,
      restore_raw, Int.cast_mul]
  ring

/-- No normalization is needed to identify a ray. -/
def decode (b : Bool) (p : ℕ) (v : ℕ → ℂ) (i j k : ℕ) :=
  let t := restore b p v
  if b then
    ∑ y ∈ Finset.range 2, (pm (y*k) : ℂ) * t (zeroWord true j y ((i+y)%2))
  else
    ∑ y ∈ Finset.range 2, ∑ z ∈ Finset.range 2,
      (pm (y*z+y*j+z*k) : ℂ) * t (zeroWord false ((i+y+z)%2) y z)

theorem member (b : Bool) (i j k : ℕ) (hi : i < 2) (hj : j < 2) (hk : k < 2) :
    zeroWord b i j k ∈ zeroWords b := by
  have h : i = 0 ∨ i = 1 := by omega
  have l : j = 0 ∨ j = 1 := by omega
  have t : k = 0 ∨ k = 1 := by omega
  cases b <;> rcases h with rfl|rfl <;> rcases l with rfl|rfl <;> rcases t with rfl|rfl <;> decide

theorem slice (b : Bool) (p : ℕ) (x y : ℂ) (w : ℕ) (hp : p < 4)
    (hw : w ∈ zeroWords b) :
    restore b p (projected b x y) w = F x y * x / 16 * (corrected b p w : ℂ) := by
  have c := all_ok b
  simp only [allPivots,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at c
  rw [restore_entry b p x y w hp hw, (c p hp w hw).2]

theorem ccz (b : Bool) (p : ℕ) (x y : ℂ) (i j k : ℕ)
    (hp : p < 4) (hi : i < 2) (hj : j < 2) (hk : k < 2) :
    decode b p (projected b x y) i j k =
    F x y * x / 16 * (if b then 4 else 8) * (pm (i*j*k) : ℂ) := by
  have c : decodes b = true := by
    cases b
    · exact full_A.2.2.2.2.2
    · exact full_B.2.2.2.2.2
  simp only [decodes,List.all_eq_true,List.mem_range,beq_iff_eq] at c
  have u : decode b p (projected b x y) i j k =
      F x y * x / 16 * (decoded b p i j k : ℂ) := by
    cases b
    · simp only [decode,decoded,Bool.false_eq_true,if_false,Finset.sum_range_succ,
        Finset.sum_range_zero,zero_add,sumBit, Int.cast_add,Int.cast_mul]
      have hh := fun r s (hr : r < 2) (hs : s < 2) =>
        slice false p x y _ hp (member false ((i+r+s)%2) r s (by omega) hr hs)
      rw [hh 0 0 (by decide) (by decide),hh 0 1 (by decide) (by decide),
          hh 1 0 (by decide) (by decide),hh 1 1 (by decide) (by decide)]
      ring
    · simp only [decode,decoded,if_true,Finset.sum_range_succ,
        Finset.sum_range_zero,zero_add,sumBit, Int.cast_add,Int.cast_mul]
      have hh := fun r (hr : r < 2) =>
        slice true p x y _ hp (member true j r ((i+r)%2) hj hr (by omega))
      rw [hh 0 (by decide),hh 1 (by decide)]
      ring
  rw [u,c p hp i hi j hj k hk]
  cases b <;> norm_num <;> ring

#print axioms ccz
#print axioms flip_first
end
end SevenDecode
