/- The packed integer Gram matrix is the compression of the unnormalized
signed Pauli sum to the first two symmetric weight vectors. The complex
matrix entries below are computed directly on computational basis words. -/
import SevenLogical
import SevenMomentAll
namespace SevenMatrix
open SevenFlags SevenBits SevenGame SevenSieve SevenLinear SevenUniversal Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

def unit (n : ℕ) : ℂ := I ^ (n%4)

def impulse (g u i : ℕ) : ℂ :=
  if wt (u ^^^ shift g) = i then unit (phase g + 2*wt (u &&& clock g)) else 0

def entry (l : Labels) (i j : ℕ) : ℂ :=
  (l.map fun g => ((SevenFlags.weight j).map fun u => impulse g u i).sum).sum

def packed (m : M) : ℝ × ℝ × ℝ × ℝ := (m.a,m.d,m.r,m.i)
def view (x y z : ℂ) : ℝ × ℝ × ℝ × ℝ := (x.re,y.re,z.re,z.im)

theorem plus (m n : M) : packed (m.plus n) = packed m + packed n := by
  simp [packed,M.plus,Prod.mk_add_mk]

theorem add (a b c x y z : ℂ) :
    view (a+x) (b+y) (c+z) = view a b c + view x y z := by
  simp [view,Prod.mk_add_mk]

theorem parts (n : ℕ) :
    (unit n).re = ((if n%4=0 then 1 else if n%4=2 then -1 else 0 : ℤ):ℝ) ∧
    (unit n).im = ((if n%4=1 then 1 else if n%4=3 then -1 else 0 : ℤ):ℝ) := by
  have h : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
  unfold unit
  rcases h with h|h|h|h <;> rw [h] <;> norm_num [pow_succ]

theorem first (g u : ℕ) : packed (term g u 1) = view (impulse g u 1) 0 0 := by
  by_cases h : wt (u ^^^ shift g) = 1 <;>
    simp [packed,term,view,impulse,h,M.scalar,(parts _).1]

theorem second (g u : ℕ) :
    packed (term g u 2) = view 0 (impulse g u 2) (impulse g u 1) := by
  by_cases h : wt (u ^^^ shift g) = 2
  · simp [packed,term,view,impulse,h,(parts _).1]
  by_cases e : wt (u ^^^ shift g) = 1 <;>
    simp [packed,term,view,impulse,h,e,M.scalar,(parts _).1,(parts _).2]

theorem total (l : Labels) (r : ℕ → M) (a b c : ℕ → ℂ)
    (k : ∀ g, packed (r g) = view (a g) (b g) (c g)) :
    packed (sumM (l.map r)) = view (l.map a).sum (l.map b).sum (l.map c).sum := by
  induction l with
  | nil => simp [sumM,packed,M.scalar,view]
  | cons g l ih =>
    simp only [List.map_cons,List.sum_cons]
    change packed ((r g).plus (sumM (l.map r))) = _
    rw [plus,k,ih,add]

theorem compression (l : Labels) :
    packed (SevenFlags.gram l) = view (entry l 1 1) (entry l 2 2) (entry l 1 2) := by
  unfold SevenFlags.gram entry
  apply total
  intro g
  rw [plus,total _ _ (fun u => impulse g u 1) (fun _ => 0) (fun _ => 0) (first g),
    total _ _ (fun _ => 0) (fun u => impulse g u 2) (fun u => impulse g u 1) (second g),← add]
  simp

theorem fast (l : Labels) (e : ∀ g ∈ l, g < 32768) :
    packed (fastGram l) = view (entry l 1 1) (entry l 2 2) (entry l 1 2) := by
  rw [← SevenMomentAll.exact_gram l e,compression]

/-- Matrix elements of a decoding map on arbitrary pairs of weight columns. -/
def isometry (l : Labels) (c : Coeff) :=
  ∀ i < 8, ∀ j < 8, entry l i j =
    16 * ∑ w ∈ Finset.range 8, conj (c w i) * c w j

theorem matrix {l : Labels} {c : Coeff} (e : ∀ g ∈ l, g < 32768)
    (d : isometry l c) : SevenLinear.gram (Finset.range 8) c (fastGram l) := by
  have t := fast l e
  rw [d 1 (by decide) 1 (by decide),d 2 (by decide) 2 (by decide),
      d 1 (by decide) 2 (by decide)] at t
  simp only [packed,view,Prod.mk.injEq,mul_re,mul_im,Complex.re_sum,Complex.im_sum,
    conj_re,conj_im,re_ofNat,im_ofNat,zero_mul,sub_zero,add_zero,neg_mul,sub_neg_eq_add] at t
  unfold SevenLinear.gram
  simpa only [normSq_apply,cross,area,sub_eq_add_neg] using t

#print axioms fast
#print axioms matrix
end
end SevenMatrix
