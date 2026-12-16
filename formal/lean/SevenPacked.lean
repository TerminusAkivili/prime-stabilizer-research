/- Relate two-row column coordinates to the integer masks in the sieve. -/
import SevenNormalize
namespace SevenPacked
open SevenSieve SevenBits SevenFlags SevenColumns SevenNormalize

def pack (a b c d e t : ℕ) :=
  2*(a%2)+4*(b%2)+8*(c%2)+16*(d%2)+32*(e%2)+64*(t%2)

def digits (w : ℕ) := [bit w 0,bit w 1,bit w 2,bit w 3,bit w 4,bit w 5,bit w 6]

set_option maxHeartbeats 3000000

theorem components (a b c d e t : ℕ) :
    shift (label a b c d e t) = pack a b c d e t ∧
    clock (label a b c d e t) = pack (a/2) (b/2) (c/2) (d/2) (e/2) (t/2) := by
  unfold shift clock label letter pack
  omega

theorem slots (a b c d e t : ℕ) :
    digits (pack a b c d e t) = [0,a%2,b%2,c%2,d%2,e%2,t%2] := by
  norm_num [digits,pack,bit]
  omega

theorem bit_and (w z j : ℕ) : bit (w &&& z) j = bit w j * bit z j := by
  change (w &&& z)/2^j % 2^1 = w/2^j % 2^1 * (z/2^j % 2^1)
  rw [Nat.and_div_two_pow,Nat.and_mod_two_pow]
  norm_num
  rcases Nat.mod_two_eq_zero_or_one (w/2^j) with h|h <;>
    rcases Nat.mod_two_eq_zero_or_one (z/2^j) with k|k <;> rw [h,k] <;> decide

theorem count_pair (w z : ℕ) :
    wt (w &&& z) = (List.zipWith (· * ·) (digits w) (digits z)).sum := by
  simp only [digits,wt,bit_and,List.zipWith,List.sum_cons,List.sum_nil]
  omega

def unpack (w : ℕ) := (List.zipWith (fun x z => x+2*z) (digits (shift w)) (digits (clock w))).drop 1

theorem retrieve (a b c d e t : ℕ) :
    unpack (label a b c d e t) = [a%4,b%4,c%4,d%4,e%4,t%4] := by
  rw [unpack,(components _ _ _ _ _ _).1,(components _ _ _ _ _ _).2,slots,slots]
  simp only [List.zipWith,List.drop_succ_cons,List.drop_zero,List.cons.injEq]
  simp only [and_true]
  omega

theorem modsum (l : List ℕ) : xs l % 2 = l.sum % 2 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (a ^^^ xs l)%2^1 = (a+l.sum)%2
    rw [Nat.xor_mod_two_pow]
    norm_num
    rw [ih]
    rcases Nat.mod_two_eq_zero_or_one a with h|h <;>
      rcases Nat.mod_two_eq_zero_or_one l.sum with k|k <;> rw [h,k] <;> norm_num <;> omega

theorem commute_pair (a b c d e t : ℕ)
    (h : xs ([a,b,c,d,e].map cross) = cross t) :
    SevenSieve.comm (label a b c d e t)
      (label (a/4) (b/4) (c/4) (d/4) (e/4) (t/4)) = true := by
  have u := modsum ([a,b,c,d,e].map cross)
  rw [h] at u
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cross] at u
  simp only [SevenSieve.comm,beq_iff_eq,(components _ _ _ _ _ _).1,
    (components _ _ _ _ _ _).2,count_pair,slots,List.zipWith,List.sum_cons,
    List.sum_nil, Nat.div_div_eq_div_mul,show 4*2=8 from rfl]
  simp only [Nat.mul_comm] at u ⊢
  omega

def residues (w : ℕ) := w % 4

theorem no_zero {a b c d e t : ℕ}
    (h : ∃ x ∈ [t,a,b,c,d,e], x%4 ≠ 0) : label a b c d e t ≠ 0 := by
  intro k
  have r := retrieve a b c d e t
  rw [k,show unpack 0 = [0,0,0,0,0,0] by decide] at r
  simp only [List.cons.injEq] at r
  simp [r.1.symm,r.2.1.symm,r.2.2.1.symm,r.2.2.2.1.symm,
    r.2.2.2.2.1.symm,r.2.2.2.2.2.1.symm] at h

theorem row_eq_false {x : ℕ} (h : x%4 ^^^ (x/4) ≠ 0) : x%4 ≠ x/4 := by
  intro k
  rw [k,Nat.xor_self] at h
  contradiction

theorem independent {a b c d e t : ℕ}
    (ha : a < 16) (hb : b < 16) (hc : c < 16)
    (hd : d < 16) (he : e < 16) (ht : t < 16)
    (h : ∀ r ∈ ([1,2,3] : List ℕ), ∃ x ∈ [t,a,b,c,d,e], row r x ≠ 0) :
    let u := label a b c d e t
    let v := label (a/4) (b/4) (c/4) (d/4) (e/4) (t/4)
    u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v := by
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  simp only [row,show (1:ℕ) == 1 from rfl,if_true] at h₁
  have qa := Nat.mod_eq_of_lt (show a/4 < 4 by omega)
  have qb := Nat.mod_eq_of_lt (show b/4 < 4 by omega)
  have qc := Nat.mod_eq_of_lt (show c/4 < 4 by omega)
  have qd := Nat.mod_eq_of_lt (show d/4 < 4 by omega)
  have qe := Nat.mod_eq_of_lt (show e/4 < 4 by omega)
  have qt := Nat.mod_eq_of_lt (show t/4 < 4 by omega)
  refine ⟨no_zero h₁,no_zero ?_,?_⟩
  · simpa [qa,qb,qc,qd,qe,qt,row] using h₂
  · intro hq
    have m := retrieve a b c d e t
    rw [hq,retrieve] at m
    simp only [qa,qb,qc,qd,qe,qt,List.cons.injEq] at m
    simp [row,m.1.symm,m.2.1.symm,m.2.2.1.symm,m.2.2.2.1.symm,
      m.2.2.2.2.1.symm,m.2.2.2.2.2.1.symm] at h₃

end SevenPacked
