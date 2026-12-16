/- Both global maxima and the sharp first-direction criterion for
signed paths. The invariant is expressed in the Bloch coordinates. -/
import SevenPlaced
namespace SevenOptimum
open SevenGame SevenFirst SevenPlaced

def allChoices (f : Counts → ℂ → ℂ → Set ℝ) (x y : ℂ) : Set ℝ :=
  {v | ∃ t ∈ types, v ∈ f t x y}

theorem occurs (x y z : ℕ) :
    (x,y,z) ∈ types ↔ 0 < x+y+z ∧ x+y+z ≤ 7 := by
  simp only [types,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
     bne_iff_ne,Prod.mk.injEq]
  constructor
  · rintro ⟨a,ha,b,hb,c,⟨hc,hn⟩,rfl,rfl,rfl⟩
    omega
  · intro h
    exact ⟨x,by omega,y,by omega,z,⟨by omega,by omega⟩,rfl,rfl,rfl⟩

theorem rates (x y : ℂ) (h : Complex.normSq x + Complex.normSq y = 1) :
    IsGreatest (allChoices changing x y) (m3 x y/2) ∧
    IsGreatest (allChoices constant x y) (m3 x y/3) := by
  have b := all_first (0,0,7) ((occurs _ _ _).mpr (by decide)) x y h
  have t : target (0,0,7) = 48 := by decide +kernel
  have a : available (0,0,7) = true := by decide +kernel
  rw [t,if_pos a] at b
  have e : ((48:ℤ):ℝ) * m3 x y / 96 = m3 x y/2 := by norm_num; ring
  rw [e] at b
  have n : 0 ≤ m3 x y := by
    rw [invariant _ _ h]
    exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  constructor
  · refine ⟨⟨_,(occurs 0 0 7).mpr (by decide),b.1.1⟩,?_⟩
    rintro v ⟨t,ht,r⟩
    refine le_trans ((all_first t ht x y h).1.2 r) ?_
    unfold target
    split_ifs <;> norm_num <;> linarith
  · refine ⟨⟨_,(occurs 0 0 7).mpr (by decide),b.2.1⟩,?_⟩
    rintro v ⟨t,ht,r⟩
    refine le_trans ((all_first t ht x y h).2.2 r) ?_
    split <;> linarith

theorem sharp (t : Counts) (ht : t ∈ types) (x y : ℂ)
    (h : Complex.normSq x + Complex.normSq y = 1) (hn : 0 < m3 x y) :
    IsGreatest (changing t x y) (m3 x y/2) ↔ top t = true := by
  have k := (all_first t ht x y h).1
  constructor
  · intro g
    have q := g.unique k
    by_contra p
    unfold target at q
    rw [if_neg p] at q
    split at q <;> norm_num at q <;> linarith
  · intro r
    unfold target at k
    rw [if_pos r] at k
    convert k using 1
    norm_num
    ring

#print axioms sharp
#print axioms rates
end SevenOptimum
