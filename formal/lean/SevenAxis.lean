/- Annihilating both tensor powers on one axis forces a nonempty
even-weight word with negative sign. The domain is a list of signed
Paulis. The character sums use only the words on the specified axis. -/
import SevenOdd

namespace SevenAxis
open SevenOdd SevenBits SevenFlags SevenSieve

structure Group (h : Labels) : Prop where
  identity : 0 ∈ h
  signs : ∀ x, x ∈ h → 16384+x ∉ h
  closed : ∀ g ∈ h, ∀ k ∈ h, mul g k ∈ h
  abelian : ∀ g ∈ h, ∀ k ∈ h, comm g k = true

def supportAt (a g : ℕ) := if a = 128 then clock g else shift g
def termAt (a : ℕ) (minus : Bool) (g : ℕ) : ℤ :=
  let x := supportAt a g
  let h := if minus && wt x % 2 == 1 then (-1 : ℤ) else 1
  if g = a*x then h else if g = negWord a x then -h else 0

def vanish (h : Labels) (a : ℕ) :=
  (h.map (termAt a false)).sum = 0 ∧ (h.map (termAt a true)).sum = 0

def desired (h : Labels) (a : ℕ) :=
  ∃ x : ℕ, x < 128 ∧ x ≠ 0 ∧ wt x % 2 = 0 ∧ negWord a x ∈ h

theorem support_bound (a g : ℕ) : supportAt a g < 128 := by
  unfold supportAt shift clock
  split <;> omega

theorem zero (a : ℕ) (b : Bool) : termAt a b 0 = 1 := by
  have e : supportAt a 0 = 0 := by simp [supportAt,shift,clock]
  rw [termAt]
  simp only [e,mul_zero,↓reduceIte]
  cases b <;> decide

theorem negative (h : Labels) (f : ℕ → ℤ) (hid : 0 ∈ h) (hi : f 0 = 1)
    (hs : (h.map f).sum = 0) : ∃ g ∈ h, f g < 0 := by
  by_contra! q
  have p (g : ℕ) (hg : g ∈ h) : 0 ≤ f g := q g hg
  have y : f 0 ≤ (h.map f).sum := by
    clear hs hi q
    induction h with
    | nil => contradiction
    | cons a t ih =>
      have n := p a (List.Mem.head _)
      rw [List.map_cons,List.sum_cons]
      have u : ∀ g ∈ t, 0 ≤ f g := fun g hg => p g (.tail _ hg)
      rcases List.mem_cons.mp hid with rfl|hid
      · have v : 0 ≤ (t.map f).sum := by
          apply List.sum_nonneg
          intro x hx
          obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
          exact u z hz
        omega
      · have v := ih hid u
        omega
  omega

theorem axis {h : Labels} (grp : Group h) {a : ℕ} (ha : a ∈ axes)
    (hv : vanish h a) : desired h a := by
  obtain ⟨g,hg,eg⟩ := negative _ _ grp.identity (zero a false) hv.1
  obtain ⟨k,hk,ek⟩ := negative _ _ grp.identity (zero a true) hv.2
  let x := supportAt a g
  let y := supportAt a k
  have hx : x < 128 := support_bound _ _
  have hy : y < 128 := support_bound _ _
  have u : negWord a x ∈ h := by
    have w : g = negWord a x := by
      change (if g = a*x then (1:ℤ) else if g = negWord a x then -1 else 0) < 0 at eg
      split at eg
      · omega
      · split at eg <;> first | assumption | omega
    rw [← w]; exact hg
  have finish : ∀ z < 128, wt z % 2 = 0 → negWord a z ∈ h → desired h a := by
    intro z hz he hz'
    refine ⟨z,hz,?_,he,hz'⟩
    intro r
    rw [negWord,r,mul_zero] at hz'
    exact grp.signs 0 grp.identity hz'
  by_cases ox : wt x % 2 = 0
  · exact finish x hx ox u
  by_cases oy : wt y % 2 = 0
  · have hy' : wt (supportAt a k) % 2 = 0 := oy
    simp [termAt,hy'] at ek
    apply finish y hy oy
    have w : k = negWord a y := by
      unfold y
      split at ek
      · omega
      · split at ek <;> first | assumption | omega
    rw [← w]; exact hk
  · have hy' : wt (supportAt a k) % 2 = 1 := by change wt y % 2 = 1; omega
    simp [termAt,hy'] at ek
    have w : k = a*y := by
      unfold y
      split at ek
      · assumption
      · split at ek <;> omega
    have v : a*y ∈ h := w ▸ hk
    obtain ⟨hz,ev,mu⟩ := combine ha hx hy (by omega) (by omega)
    exact finish _ hz ev (mu ▸ grp.closed _ u _ v)

#print axioms axis
end SevenAxis
