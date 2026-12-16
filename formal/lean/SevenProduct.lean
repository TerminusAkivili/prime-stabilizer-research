/- Multiplication of the packed real-signed Pauli labels. Commutation
makes the exponent even after removal of the Y factors. -/
import SevenSites
namespace SevenProduct
open SevenSites SevenBits SevenFlags SevenSieve
set_option maxHeartbeats 4000000

theorem bit_xor (w z j : ℕ) : bit (w ^^^ z) j = (bit w j + bit z j)%2 := by
  change (w ^^^ z)/2^j % 2^1 = (w/2^j % 2^1 + (z/2^j % 2^1))%2
  rw [Nat.xor_div_two_pow,Nat.xor_mod_two_pow]
  simp only [pow_one]
  rcases Nat.mod_two_eq_zero_or_one (w/2^j) with h|h <;>
    rcases Nat.mod_two_eq_zero_or_one (z/2^j) with k|k <;> rw [h,k] <;> decide

theorem parity (x y z : ℕ) :
    wt ((x ^^^ y) &&& z)%2 = (wt (x &&& z) + wt (y &&& z))%2 := by
  have e (i : ℕ) :
      bit ((x ^^^ y) &&& z) i = (bit (x &&& z) i + bit (y &&& z) i)%2 := by
    simp only [bit_and,bit_xor]
    rw [← add_mul]
    have u := Nat.mod_two_eq_zero_or_one (z/2^i)
    change bit z i = 0 ∨ bit z i = 1 at u
    rcases u with u|u <;> rw [u] <;> simp
  simp only [wt,e]
  omega

theorem other (x y z : ℕ) :
    wt (z &&& (x ^^^ y))%2 = (wt (z &&& x) + wt (z &&& y))%2 := by
  rw [Nat.and_comm z,Nat.and_comm z x,Nat.and_comm z y,parity]

theorem axes (a b : ℕ) :
    shift ((a ^^^ b)%16384) = shift a ^^^ shift b ∧
    clock ((a ^^^ b)%16384) = clock a ^^^ clock b := by
  have e : (a ^^^ b)%128 = a%128 ^^^ b%128 := Nat.xor_mod_two_pow (n:=7)
  have f : ((a ^^^ b)/128)%128 = a/128%128 ^^^ b/128%128 := by
    rw [show (a ^^^ b)/128 = a/128 ^^^ b/128 from Nat.xor_div_two_pow (n:=7)]
    exact Nat.xor_mod_two_pow (n:=7)
  unfold shift clock
  rw [← e,← f]
  omega

theorem small (w : ℕ) : wt w ≤ 7 := by unfold wt bit; omega

theorem even (a b : ℕ) (c : SevenSieve.comm a b = true) :
    (phase a + phase b + 2*wt (shift a &&& clock b) + 8 -
      phase ((a ^^^ b)%16384))%2 = 0 := by
  simp only [SevenSieve.comm,beq_iff_eq] at c
  simp only [phase,(axes a b).1,(axes a b).2]
  have u := parity (shift a) (shift b) (clock a ^^^ clock b)
  have v := other (clock a) (clock b) (shift a)
  have w := other (clock a) (clock b) (shift b)
  have l := small ((shift a ^^^ shift b) &&& (clock a ^^^ clock b))
  omega

theorem closed (a b : ℕ) (c : SevenSieve.comm a b = true) : SevenSieve.mul a b < 32768 := by
  have e := even a b c
  unfold SevenSieve.mul
  dsimp only
  omega

#print axioms closed
end SevenProduct
