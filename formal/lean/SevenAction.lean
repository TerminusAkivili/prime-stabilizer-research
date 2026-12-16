/- The encoded product acts as the two physical Paulis in succession.
We use the ket convention i^(number of Y sites) X^x Z^z. -/
import SevenDecoderTest
namespace SevenAction
open SevenFlags SevenSieve SevenBits SevenMatrix SevenProduct Complex
noncomputable section
set_option maxHeartbeats 2000000

theorem unsigned (a b : ℕ) (h : SevenSieve.comm a b = true) :
    SevenSieve.mul a b % 16384 = (a ^^^ b)%16384 := by
  have r := even a b h
  unfold SevenSieve.mul
  dsimp only
  omega

theorem effect (a b : ℕ) (h : SevenSieve.comm a b = true) :
    shift (SevenSieve.mul a b) = shift a ^^^ shift b ∧
    clock (SevenSieve.mul a b) = clock a ^^^ clock b := by
  rw [← (axes a b).1,← (axes a b).2,← unsigned a b h]
  unfold shift clock
  omega

theorem phases (a b : ℕ) (h : SevenSieve.comm a b = true) :
    phase (SevenSieve.mul a b) % 4 =
      (phase a + phase b + 2*wt (shift a &&& clock b)) % 4 := by
  let t := (a ^^^ b)%16384
  have r := even a b h
  have d : phase (SevenSieve.mul a b) = phase t + 2*(SevenSieve.mul a b/16384) := by
    unfold phase
    rw [(effect a b h).1,(effect a b h).2]
    dsimp only [t]
    rw [(axes a b).1,(axes a b).2]
    omega
  have s : phase t ≤ 7 := by
    have u := small (shift t &&& clock t)
    unfold phase
    have f : t < 16384 := Nat.mod_lt _ (by decide)
    omega
  rw [d]
  dsimp only [t] at *
  unfold SevenSieve.mul
  dsimp only
  omega

def power (g u : ℕ) := phase g + 2 * wt (u &&& clock g)

theorem total_power {a b : ℕ} (h : SevenSieve.comm a b = true) (u : ℕ) :
    power (SevenSieve.mul a b) u % 4 =
      (power a u + power b (u ^^^ shift a)) % 4 := by
  have p := phases a b h
  have v := other (clock a) (clock b) u
  have w := parity u (shift a) (clock b)
  unfold power
  rw [(effect a b h).2]
  omega

theorem fourth (n : ℕ) : SevenMatrix.unit n = I^n := by
  have e : I^4 = 1 := by norm_num [pow_succ]
  have h : I^(n%4+4*(n/4)) = I^(n%4) := by rw [pow_add,pow_mul,e,one_pow,mul_one]
  rw [Nat.mod_add_div] at h
  exact h.symm

def successive (a b u i : ℕ) : ℂ :=
  if wt ((u ^^^ shift a) ^^^ shift b) = i then
    I ^ power a u * I ^ power b (u ^^^ shift a) else 0

theorem action {a b : ℕ} (h : SevenSieve.comm a b = true) (u i : ℕ) :
    impulse (SevenSieve.mul a b) u i = successive a b u i := by
  change (if wt (u ^^^ shift (SevenSieve.mul a b)) = i then
    SevenMatrix.unit (power (SevenSieve.mul a b) u) else 0) = _
  rw [(effect a b h).1,← Nat.xor_assoc,successive,← pow_add,← fourth]
  unfold SevenMatrix.unit
  rw [total_power h u]

def measured (l : Labels) (b i j : ℕ) : ℂ :=
  (l.map fun a => ((SevenFlags.weight j).map fun u => successive a b u i).sum).sum

theorem reading {l : Labels} {b : ℕ} (h : SevenCover.logical l b) (i j : ℕ) :
    SevenMatrix.entry (l.map (SevenSieve.mul · b)) i j = measured l b i j := by
  rw [SevenMatrix.entry,List.map_map,measured]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp_apply,action (h.2.2 a ha).1]

#print axioms action
#print axioms reading
end
end SevenAction
