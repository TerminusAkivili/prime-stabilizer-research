/- From six vanishing physical product projections to the exact input
lists of the signed-core sieve. The signs are those of SevenFlags. -/
import SevenTensor
namespace SevenProjection
open SevenTensor SevenOdd SevenAxis SevenBits SevenFlags SevenCoreReduction Complex
noncomputable section

theorem arithmetic {a g : ℕ} (ha : a ∈ axes) (hg : g < 32768) (b : Bool) :
    termAt a b g = pm (g/16384) * character a b 7 (shift g) (clock g) := by
  have s : supportAt a g = SevenTensor.sup a (shift g) (clock g) := rfl
  have i : g = a * supportAt a g ↔ SevenTensor.pure a (shift g) (clock g) ∧ g/16384 = 0 := by
    simp [axes] at ha
    rcases ha with rfl|rfl|rfl <;>
      norm_num [supportAt,shift,clock,SevenTensor.pure] <;> omega
  have j : g = negWord a (supportAt a g) ↔ SevenTensor.pure a (shift g) (clock g) ∧ g/16384 = 1 := by
    simp [axes] at ha
    rcases ha with rfl|rfl|rfl <;>
      norm_num [supportAt,shift,clock,negWord,SevenTensor.pure] <;> omega
  simp only [termAt,character,total_weight,← s,sgn]
  by_cases h : SevenTensor.pure a (shift g) (clock g)
  · have k : g/16384 = 0 ∨ g/16384 = 1 := by omega
    rcases k with k|k <;> simp [i,j,h,k,pm]
    split <;> simp
  · simp [i,j,h]

def signedKet (a : ℕ) (b : Bool) (g w : ℕ) :=
  (pm (g/16384) : ℂ) * tensor a b 7 (shift g) (clock g) w
def projection (a : ℕ) (b : Bool) (h : Labels) (w : ℕ) :=
  (h.map (fun g => signedKet a b g w)).sum

def annihilates (a : ℕ) (b : Bool) (h : Labels) :=
  ∀ w < 128, projection a b h w = 0

theorem zero (a : ℕ) (b : Bool) (n : ℕ) (v : ℕ → ℂ) (h : ∀ w < 2^n, v w = 0) :
    read a b n v = 0 := by
  induction n generalizing v with
  | zero => exact h 0 (by decide)
  | succ n ih =>
    rw [pow_succ] at h
    rw [SevenTensor.read,ih _ (fun w hw => h _ (by omega)),ih _ (fun w hw => h _ (by omega))]
    ring

theorem plus (a : ℕ) (b : Bool) (n : ℕ) (u v : ℕ → ℂ) :
    read a b n (fun w => u w + v w) = read a b n u + read a b n v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    rw [SevenTensor.read,SevenTensor.read,SevenTensor.read,ih (fun w => u (2*w)) (fun w => v (2*w)),
      ih (fun w => u (2*w+1)) (fun w => v (2*w+1))]
    ring

theorem overlap {a g : ℕ} (ha : a ∈ axes) (hg : g < 32768) (b : Bool) :
    read a b 7 (signedKet a b g) = (termAt a b g : ℂ) := by
  have x : shift g < 2^7 := Nat.mod_lt _ (by decide : 0 < 128)
  have z : clock g < 2^7 := Nat.mod_lt _ (by decide : 0 < 128)
  unfold signedKet
  rw [read_mul,SevenTensor.inner b ha x z,arithmetic ha hg,Int.cast_mul]

theorem sum {h : Labels} (bits : ∀ g ∈ h, g < 32768) {a : ℕ} (ha : a ∈ axes) (b : Bool) :
    read a b 7 (projection a b h) = ((h.map (termAt a b)).sum : ℂ) := by
  induction h with
  | nil =>
    rw [zero _ _ _ _ (by simp [projection])]
    simp
  | cons g h ih =>
    have e : projection a b (g::h) = fun w => signedKet a b g w + projection a b h w := by
      funext w; simp [projection]
    rw [e,plus,overlap ha (bits g (.head _)),ih (fun k hk => bits k (.tail _ hk)),
      List.map_cons,List.sum_cons,Int.cast_add]

theorem axis_vanish {h : Labels} (bits : ∀ g ∈ h, g < 32768) {a : ℕ} (ha : a ∈ axes)
    (kill : ∀ b, annihilates a b h) : vanish h a := by
  have q (b : Bool) : (h.map (termAt a b)).sum = 0 := by
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_zero,← sum bits ha,zero a b 7 _ (kill b)]
  exact ⟨q false,q true⟩

theorem six_axes {h : Labels} (grp : Group h) (bits : ∀ g ∈ h, g < 32768)
    (kill : ∀ a ∈ axes, ∀ b, annihilates a b h) :
    ∃ a b c, selected h a b c ∧
      ∃ s, s.Perm (SevenSites.sites a b c) ∧ coveredSeed s := by
  apply SevenCoreReduction.reduce grp
  · exact axis_vanish bits (by decide) (kill _ (by decide))
  · exact axis_vanish bits (by decide) (kill _ (by decide))
  · exact axis_vanish bits (by decide) (kill _ (by decide))

#print axioms six_axes
end
end SevenProjection
