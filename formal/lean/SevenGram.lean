/- The rank-one test is necessary for a nonzero successful column map.
After the six zero conditions it suffices to know the output line on
just the two nonstabilizer ratios 2 and 3. -/
import SevenLinear
import SevenSieve
namespace SevenGram
open SevenGame SevenLinear SevenSieve Complex
noncomputable section
variable {ι : Type} {s : Finset ι} {c : ι → ℕ → ℂ} {m : M}

def on_line (s : Finset ι) (c : ι → ℕ → ℂ) (u : ι → ℂ) (r : ℂ) :=
  ∃ a, ∀ w ∈ s, column (c w) 1 r = a * u w

theorem line {u : ι → ℂ} (hz : ∀ w ∈ s, six (c w))
    (h₂ : on_line s c u 2) (h₃ : on_line s c u 3) :
    ∃ x y : ℂ, ∀ w ∈ s, c w 1 = x*u w ∧ c w 2 = y*u w := by
  obtain ⟨a,r⟩ := h₂
  obtain ⟨b,t⟩ := h₃
  refine ⟨-a/10+b/120,a/30-b/240,?_⟩
  intro w hw
  have f := r w hw
  have g := t w hw
  rw [factorization (hz w hw),F] at f g
  constructor
  · linear_combination -f/10 + g/120
  · linear_combination f/30 - g/240

theorem angle (a b u : ℂ) :
    cross (a*u) (b*u) = cross a b * normSq u ∧ area (a*u) (b*u) = area a b * normSq u := by
  simp only [cross,area,normSq_apply,Complex.mul_re,Complex.mul_im]
  constructor <;> ring

theorem det {u : ι → ℂ} (hz : ∀ w ∈ s, six (c w))
    (h₂ : on_line s c u 2) (h₃ : on_line s c u 3) (hg : gram s c m) :
    m.a*m.d = m.r*m.r + m.i*m.i := by
  obtain ⟨x,y,k⟩ := line hz h₂ h₃
  obtain ⟨ha,hd,hr,hi⟩ := hg
  have adj (f : ι → ℝ) (j : ℝ) (h : ∀ w ∈ s, f w = j * normSq (u w)) :
      (∑ w ∈ s, f w) = j * ∑ w ∈ s, normSq (u w) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl h
  rw [adj _ (normSq x) (fun w hw => by rw [(k w hw).1,map_mul])] at ha
  rw [adj _ (normSq y) (fun w hw => by rw [(k w hw).2,map_mul])] at hd
  rw [adj _ (cross x y) (fun w hw => by rw [(k w hw).1,(k w hw).2,(angle _ _ _).1])] at hr
  rw [adj _ (area x y) (fun w hw => by rw [(k w hw).1,(k w hw).2,(angle _ _ _).2])] at hi
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_mul,ha,hd,hr,hi]
  simp only [normSq_apply,cross,area]
  ring

theorem rank {u : ι → ℂ} (hz : ∀ w ∈ s, six (c w)) (h₂ : on_line s c u 2)
    (h₃ : on_line s c u 3) (hg : gram s c m) {a b : ℂ}
    (hn : (∑ w ∈ s, normSq (column (c w) a b)) ≠ 0) : rankOne m = true := by
  have f := det hz h₂ h₃ hg
  simp only [rankOne,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
  refine ⟨?_,f⟩
  intro e
  have z : m.a = 0 ∧ m.d = 0 ∧ m.r = 0 ∧ m.i = 0 := by
    have t : m.a*m.a + m.r*m.r + m.i*m.i = 0 := by
      linear_combination m.a*e - f
    have p : m.a = 0 := by nlinarith [sq_nonneg m.r,sq_nonneg m.i]
    have q : m.r = 0 := by nlinarith [sq_nonneg m.i]
    have r : m.i = 0 := by nlinarith
    exact ⟨p,by omega,q,r⟩
  apply hn
  rw [born hz hg]
  simp [M.q,z.1,z.2.1,z.2.2.1,z.2.2.2]

#print axioms rank
end
end SevenGram
