/- Character of an actual product eigenstate. We use unnormalized
vectors and normalize only the bra, so sqrt 2 never enters. -/
import SevenCoreReduction
namespace SevenTensor
open Complex SevenAxis SevenBits SevenFlags SevenOdd
open scoped ComplexConjugate
noncomputable section

def seed (a : ℕ) (b : Bool) (i : ℕ) : ℂ :=
  if a = 128 then if i = b.toNat then 1 else 0
  else if i = 0 then 1 else (if b then -1 else 1) * (if a = 1 then 1 else I)

def dual (a : ℕ) (b : Bool) (i : ℕ) :=
  conj (seed a b i) / (if a = 128 then 1 else 2)

/-- Local output coordinate of i^(xz) X^x Z^z. -/
def site (a : ℕ) (b : Bool) (x z w : ℕ) :=
  let i := (w+x)%2
  I^(x*z) * (-1 : ℂ)^(z*i) * seed a b i

def pure (a x z : ℕ) : Prop :=
  if a = 1 then z = 0 else if a = 128 then x = 0 else x = z
instance (a x z : ℕ) : Decidable (pure a x z) := by unfold pure; split <;> infer_instance

def sup (a x z : ℕ) := if a = 128 then z else x
def sgn (b : Bool) (k : ℕ) : ℤ := if b && k%2 == 1 then -1 else 1
def expect (a : ℕ) (b : Bool) (x z : ℕ) : ℤ :=
  if pure a x z then sgn b (sup a x z) else 0

set_option maxHeartbeats 2000000
theorem local_overlap {a x z : ℕ} (b : Bool)
    (ha : a ∈ axes) (hx : x < 2) (hz : z < 2) :
    dual a b 0 * site a b x z 0 + dual a b 1 * site a b x z 1 = (expect a b x z : ℂ) := by
  simp [axes] at ha
  have i : x = 0 ∨ x = 1 := by omega
  have j : z = 0 ∨ z = 1 := by omega
  rcases ha with rfl|rfl|rfl <;> cases b <;> rcases i with rfl|rfl <;>
    rcases j with rfl|rfl <;>
    norm_num [dual,seed,site,expect,pure,sgn,sup,Complex.conj_I,Complex.I_sq] <;>
    ring_nf <;> norm_num [Complex.I_sq]

def weight : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,w => w%2 + weight n (w/2)

theorem total_weight (w : ℕ) : weight 7 w = wt w := by
  norm_num [weight,wt,bit,Nat.div_div_eq_div_mul]
  omega

theorem sgn_add (b : Bool) (i j : ℕ) : sgn b (i+j) = sgn b i * sgn b j := by
  cases b with
  | false => simp [sgn]
  | true =>
    simp only [sgn,Bool.true_and,beq_iff_eq]
    split_ifs <;> norm_num <;> omega

def character (a : ℕ) (b : Bool) (n x z : ℕ) : ℤ :=
  if pure a x z then sgn b (weight n (sup a x z)) else 0

theorem parts (a x z : ℕ) :
    pure a x z ↔ pure a (x%2) (z%2) ∧ pure a (x/2) (z/2) := by
  unfold pure
  split_ifs <;> omega

theorem step (a : ℕ) (b : Bool) (n x z : ℕ) :
    character a b (n+1) x z =
       expect a b (x%2) (z%2) * character a b n (x/2) (z/2) := by
  have r : sup a (x%2) (z%2) = (sup a x z)%2 := by unfold sup; split <;> rfl
  have t : sup a (x/2) (z/2) = (sup a x z)/2 := by unfold sup; split <;> rfl
  unfold character expect
  by_cases h : pure a x z
  · obtain ⟨l,u⟩ := (parts a x z).mp h
    rw [if_pos h,if_pos l,if_pos u,r,t,weight,sgn_add]
  · rw [if_neg h]
    by_cases l : pure a (x%2) (z%2)
    · have u : ¬pure a (x/2) (z/2) := fun q => h ((parts a x z).mpr ⟨l,q⟩)
      rw [if_neg u,mul_zero]
    · rw [if_neg l,zero_mul]

/-- Contract the 2^n computational coordinates with the normalized bra. -/
def read (a : ℕ) (b : Bool) : ℕ → (ℕ → ℂ) → ℂ
  | 0,v => v 0
  | n+1,v => dual a b 0 * read a b n (fun w => v (2*w)) +
                dual a b 1 * read a b n (fun w => v (2*w+1))

def tensor (a : ℕ) (b : Bool) : ℕ → ℕ → ℕ → ℕ → ℂ
  | 0,_,_,_ => 1
  | n+1,x,z,w => site a b (x%2) (z%2) (w%2) * tensor a b n (x/2) (z/2) (w/2)

theorem read_mul (a : ℕ) (b : Bool) (n : ℕ) (u : ℂ) (v : ℕ → ℂ) :
    read a b n (fun w => u*v w) = u * read a b n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [read,read,ih (fun w => v (2*w)),ih (fun w => v (2*w+1))]
    ring

theorem inner {a : ℕ} (b : Bool) (ha : a ∈ axes) {n x z : ℕ} (hx : x < 2^n) (hz : z < 2^n) :
    read a b n (tensor a b n x z) = (character a b n x z : ℂ) := by
  induction n generalizing x z with
  | zero =>
    have h : x = 0 := by omega
    have j : z = 0 := by omega
    simp [h,j,character,tensor,read,pure,weight,sgn]
  | succ n ih =>
    rw [pow_succ] at hx hz
    have k := ih (x := x/2) (z := z/2) (by omega) (by omega)
    have e := local_overlap b ha (Nat.mod_lt x (by decide : 0 < 2))
                                (Nat.mod_lt z (by decide : 0 < 2))
    rw [read,step,Int.cast_mul,← e]
    simp only [tensor,show ∀ i : ℕ, (2*i)%2 = 0 by intro; omega,
      show ∀ i : ℕ, (2*i+1)%2 = 1 by intro; omega,
      show ∀ i : ℕ, (2*i)/2 = i by intro; omega,
      show ∀ i : ℕ, (2*i+1)/2 = i by intro; omega]
    rw [read_mul,read_mul,k]
    ring

#print axioms inner
end
end SevenTensor
