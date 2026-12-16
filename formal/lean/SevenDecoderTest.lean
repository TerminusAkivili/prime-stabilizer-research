/- Turn the matrix element identities of a Clifford decoder into the
actual test used in the signed-core computation, with no rank or
spectral hypothesis on the integer tables. -/
import SevenMatrix
import SevenProduct
namespace SevenDecoderTest
open SevenFlags SevenBits SevenGame SevenSieve SevenLinear SevenUniversal SevenMatrix Complex
open SevenLogical
noncomputable section
set_option maxHeartbeats 1400000

def orderY (p : ℕ) := wt ((p%8) &&& (p/8)) % 4

def clifford (g : Labels) (c : Coeff) :=
  ∀ q, SevenCover.logical g q → ∃ p s : ℕ, 0 < p ∧ p < 64 ∧
    ∀ j < 8, SevenMatrix.entry (g.map (SevenSieve.mul · q)) j j =
      16 * ((pm s : ℂ) * I ^ orderY p) * amplitude (dicke c j) p

theorem real_sign {p : ℕ} (hp : p < 64) :
    orderY p = 0 ∨ orderY p = 2 ∨ coeff (p%8) (p/8) = 0 := by
  have k : (List.range 64).all (fun p =>
    orderY p == 0 || orderY p == 2 || coeff (p%8) (p/8) == 0) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq] at k
  exact or_assoc.mp (k p hp)

theorem squared {v : ℕ → ℂ} {z : ℂ}
    (h : ∀ w < 8, v w = cczSign w * z) {p : ℕ} (hp : p < 64) (s : ℕ) :
    (16 * ((pm s : ℂ)*I^orderY p) * amplitude v p).re ^ 2 =
      256 * normSq (amplitude v p) := by
  rw [amp_ray h p]
  rcases real_sign hp with e|e|e
  · rw [e]
    unfold pm
    split <;> norm_num [normSq_apply] <;> ring
  · rw [e]
    unfold pm
    split <;> norm_num [normSq_apply] <;> ring
  · rw [e]
    simp

theorem integer_read {g : Labels} {q : ℕ} (l : SevenCover.logical g q) :
    (SevenCover.entry g q : ℝ) =
      (SevenMatrix.entry (g.map (SevenSieve.mul · q)) (selected g) (selected g)).re := by
  have b : ∀ x ∈ g.map (SevenSieve.mul · q), x < 32768 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact SevenProduct.closed _ _ (l.2.2 _ hy).1
  have m := fast _ b
  simp only [packed,view,Prod.mk.injEq] at m
  unfold SevenCover.entry selected
  dsimp only
  split
  · exact m.2.1
  · exact m.1

theorem matching {g : Labels} {c : Coeff} (u : universal c) (s : preserves c)
    (d : clifford g c) : intertwines g c := by
  intro q hq
  obtain ⟨p,k,hp,hu,w⟩ := d q hq
  refine ⟨p,hp,hu,?_⟩
  rw [integer_read hq,w _ (by rcases choose g with e|e <;> rw [e] <;> decide)]
  exact squared (v:=dicke c (selected g)) (col u s _ (choose g)) hu k

theorem necessary {g : Labels} {c : Coeff} (u : universal c) (s : preserves c)
    (bits : ∀ x ∈ g, x < 32768) (d : isometry g c) (k : clifford g c)
    {a b : ℂ} (hn : (∑ w ∈ Finset.range 8, normSq (column (c w) a b)) ≠ 0) :
    SevenCover.necessary g :=
  filtered u s (matrix bits d) (matching u s k) hn

theorem represented {g : Labels} {c : Coeff} (u : universal c) (s : preserves c)
    (bits : ∀ x ∈ g, x < 32768) (d : isometry g c) (k : clifford g c)
    {a b : ℂ} (hn : (∑ w ∈ Finset.range 8, normSq (column (c w) a b)) ≠ 0)
    (trial : Good g) : SevenCover.represented g :=
  SevenCover.complete trial (necessary u s bits d k hn)

#print axioms represented
end
end SevenDecoderTest
