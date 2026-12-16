/- From the output-line property to the logical spectrum filter.
The only intertwining condition used for the filter is preservation
of the squared Pauli matrix element under the decoder. -/
import SevenNecessary
import SevenCover

namespace SevenLogical
open SevenBits SevenFlags SevenSieve SevenGame SevenUniversal SevenLinear Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000

def amplitude (v : ℕ → ℂ) (p : ℕ) : ℂ :=
  ((List.range 8).map (fun w =>
    conj (v (shiftBy p w)) * v w * (signAt p w : ℂ))).sum

def size (v : ℕ → ℂ) := ∑ w ∈ Finset.range 8, normSq (v w)

def dicke (c : Coeff) (j : ℕ) := fun w => c w j

theorem col {c : Coeff} (u : universal c) (p : preserves c) (j : ℕ)
    (hj : j = 1 ∨ j = 2) (w : ℕ) (hw : w < 8) :
    c w j = cczSign w * c 0 j := by
  have atRatio (r : ℂ) := all_ratios u 1 r w hw
  have a := atRatio 2
  have b := atRatio 3
  rw [factorization (six_zero u p w hw),factorization (six_zero u p 0 (by decide)),F] at a b
  rcases hj with rfl|rfl
  · linear_combination -a/10 + b/120
  · linear_combination a/30 - b/240

theorem size_ray {v : ℕ → ℂ} {z : ℂ}
    (h : ∀ w < 8, v w = cczSign w * z) : size v = 8 * normSq z := by
  have e (w : ℕ) (hw : w ∈ Finset.range 8) : normSq (v w) = normSq z := by
    rw [h w (Finset.mem_range.mp hw),map_mul]
    unfold cczSign pm
    split <;> simp
  rw [size, Finset.sum_congr rfl e]
  simp

theorem amp_ray {v : ℕ → ℂ} {z : ℂ}
    (h : ∀ w < 8, v w = cczSign w * z) (p : ℕ) :
    amplitude v p = (coeff (p%8) (p/8) : ℂ) * (normSq z:ℂ) := by
  let k := fun w => cczSign w * cczSign (w ^^^ (p%8)) * pm (wt (w &&& (p/8)))
  suffices ∀ l : List ℕ, (∀ x ∈ l, x < 8) →
      (l.map (fun w => conj (v (shiftBy p w)) * v w * (signAt p w:ℂ))).sum =
        ((l.map k).sum:ℤ) * (normSq z:ℂ) from
    this _ (fun w hw => List.mem_range.mp hw)
  intro l
  induction l with
  | nil => simp
  | cons w l ih =>
    intro hw
    have u := hw w (.head _)
    have t : shiftBy p w < 8 := Nat.xor_lt_two_pow (n:=3) u (Nat.mod_lt _ (by decide))
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Int.cast_add,
        ih (fun i hi => hw i (.tail _ hi)),h _ u,h _ t]
    simp only [k,signAt,shiftBy,map_mul,map_intCast,Int.cast_mul,Complex.normSq_eq_conj_mul_self]
    ring

theorem sq_coeff {p : ℕ} (hp : 0 < p) (hu : p < 64) :
    (coeff (p%8) (p/8))^2 = 0 ∨ (coeff (p%8) (p/8))^2 = 16 := by
  have f : (List.range 64).all (fun p => p == 0 ||
      (coeff (p%8) (p/8))^2 == 0 || (coeff (p%8) (p/8))^2 == 16) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq] at f
  have a := f p hu
  omega

theorem spectrum {v : ℕ → ℂ} {z : ℂ}
    (h : ∀ w < 8, v w = cczSign w * z) {p : ℕ} (hp : 0 < p) (hu : p < 64) :
    normSq (amplitude v p) = 0 ∨ 4 * normSq (amplitude v p) = size v ^ 2 := by
  rw [amp_ray h p,size_ray h,map_mul]
  have zsq (x : ℤ) : normSq (x:ℂ) = ((x^2:ℤ):ℝ) := by simp [normSq_apply,sq]
  rw [zsq]
  rcases sq_coeff hp hu with a|a
  · left
    rw [a]
    simp
  · right
    rw [a]
    simp [normSq_apply]
    ring

def selected (g : Labels) := if (fastGram g).a == 0 then 2 else 1

theorem choose (g : Labels) : selected g = 1 ∨ selected g = 2 := by
  unfold selected
  split <;> simp

theorem weight {g : Labels} {c : Coeff}
    (hg : SevenLinear.gram (Finset.range 8) c (fastGram g)) :
    (SevenCover.mass g : ℝ) = 16 * size (dicke c (selected g)) := by
  unfold SevenCover.mass selected
  split
  · exact hg.2.1
  · exact hg.1

/-- An isometric Clifford decoder matches each nontrivial logical Pauli
with a nonidentity three-site label, up to a phase of absolute value one.
The physical moments are scaled by 16, so their squared moduli carry 256. -/
def intertwines (g : Labels) (c : Coeff) :=
  ∀ q, SevenCover.logical g q → ∃ p, 0 < p ∧ p < 64 ∧
    (SevenCover.entry g q : ℝ)^2 =
      256 * normSq (amplitude (dicke c (selected g)) p)

theorem filtered {g : Labels} {c : Coeff} (u : universal c) (s : preserves c)
    (hg : SevenLinear.gram (Finset.range 8) c (fastGram g)) (hd : intertwines g c)
    {a b : ℂ} (hn : (∑ w ∈ Finset.range 8, normSq (column (c w) a b)) ≠ 0) :
    SevenCover.necessary g := by
  refine ⟨(SevenUniversal.necessary u s hg hn).1,?_⟩
  intro q hq
  obtain ⟨p,hp,hu,h⟩ := hd q hq
  have k : ∀ w < 8, dicke c (selected g) w = cczSign w * c 0 (selected g) :=
    col u s _ (choose g)
  rcases spectrum k hp hu with f|f
  · left
    have e : (SevenCover.entry g q : ℝ) = 0 := by rw [f] at h; nlinarith
    exact_mod_cast e
  · right
    apply Int.cast_injective (α:=ℝ)
    rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, weight hg]
    norm_num
    linear_combination 4*h + 256*f

theorem chart {g : Labels} {c : Coeff} (u : universal c) (s : preserves c)
    (hg : SevenLinear.gram (Finset.range 8) c (fastGram g)) (hd : intertwines g c)
    {a b : ℂ} (hn : (∑ w ∈ Finset.range 8, normSq (column (c w) a b)) ≠ 0)
    (trial : Good g) : SevenCover.represented g :=
  SevenCover.complete trial (filtered u s hg hd hn)

#print axioms spectrum
#print axioms chart
end
end SevenLogical
