import AbelUnseen
import AbelQubit
import SevenAction

namespace Heptad
open Finset RankTransfer ComplexConjugate AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open SevenBits (bit wt pm)
open SevenFlags (Labels phase)
open scoped Classical BigOperators
noncomputable section
variable {n i j a b c d r u v w : ℕ}

abbrev B := ZMod 2
abbrev Space (n : ℕ) := Fin n → B
abbrev Reg := Space 7
abbrev Out := Space 3
abbrev Inp := B → ℂ

@[simp] theorem card (n : ℕ) : Fintype.card (Space n)=2^n := by simp [Space,B]

theorem binary (n : ℕ) : Elementary 2 (Space n) := by
  intro x;funext i
  change 2 • x i=0
  rw [nsmul_eq_mul,show ((2:ℕ):B)=0 by decide,zero_mul]

@[simp] theorem twice (x : Space n) : x+x=0 := by rw [← two_nsmul,binary n x]
@[simp] theorem minus (x : Space n) : -x=x := (neg_eq_of_add_eq_zero_left (twice x))

def bin (n w : ℕ) : Space n := fun i => bit w i.val

theorem bit_bound (w i : ℕ) : bit w i<2 := Nat.mod_lt _ (by decide)
@[simp] theorem bin_val (w : ℕ) (i : Fin n) : (bin n w i).val=bit w i.val := by
  rw [bin,ZMod.val_natCast,Nat.mod_eq_of_lt (bit_bound _ _)]

theorem bit_out (h : w<2^n) (e : n ≤ i) : bit w i=0 := by
  rw [bit,Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) e))]

theorem bin_inj (ha : a<2^n) (hb : b<2^n) (e : bin n a=bin n b) : a=b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have t : bit a i=bit b i := by
    by_cases k : i<n
    · simpa using congrArg ZMod.val (congrFun e ⟨i,k⟩)
    rw [bit_out ha (le_of_not_gt k),bit_out hb (le_of_not_gt k)]
  unfold bit at t
  simp only [Nat.testBit_eq_decide_div_mod_eq,t]

def wires (n : ℕ) : Fin (2^n) ≃ Space n := Equiv.ofBijective (fun i => bin n i.val)
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun x y h => Fin.ext (bin_inj x.isLt y.isLt h),by simp⟩)

def num (x : Space n) := ((wires n).symm x).val

theorem num_lt (x : Space n) : num x < 2^n := Fin.isLt _
@[simp] theorem bin_num (x : Space n) : bin n (num x)=x := (wires n).apply_symm_apply x
theorem num_bin (h : w<2^n) : num (bin n w)=w := bin_inj (num_lt _) h (bin_num _)

theorem onto (x : Space n) : ∃ w,w<2^n ∧ x=bin n w := ⟨_,num_lt _,(bin_num x).symm⟩

theorem wire_sum {M : Type} [AddCommMonoid M] (f : Space n → M) :
    ∑ x,f x = ∑ i ∈ range (2^n),f (bin n i) :=
  ((wires n).sum_comp f).symm.trans (Fin.sum_univ_eq_sum_range (fun i => f (bin n i)) _)

@[simp] theorem bin_zero (n : ℕ) : bin n 0=0 := by funext i;simp [bin,bit]

theorem bin_xor (n x y : ℕ) : bin n (x ^^^ y)=bin n x+bin n y := by
  funext i;simp only [bin,Pi.add_apply,SevenProduct.bit_xor,ZMod.natCast_mod,Nat.cast_add]

theorem num_add (x y : Space n) : num (x+y)=num x ^^^ num y := by
  apply bin_inj (num_lt _) (Nat.xor_lt_two_pow (num_lt x) (num_lt y))
  rw [bin_xor,bin_num,bin_num,bin_num]

theorem bin_mod (n w : ℕ) : bin n (w%2^n)=bin n w := by
  funext i
  have e : 2^(i.val+1) ∣ 2^n := Nat.pow_dvd_pow _ i.isLt
  have t := congrArg (· / 2^i.val) (Nat.mod_mod_of_dvd w e)
  simp only [pow_succ,Nat.mod_mul_right_div_self] at t
  exact congrArg Nat.cast t

end

end Heptad
#print axioms Heptad.bin_inj
#print axioms Heptad.wire_sum
#print axioms Heptad.num_add
