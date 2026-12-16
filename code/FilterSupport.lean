/- The incomplete-support case of the p-copy filter. -/
import PrimeFourier
open PrimeFourier PrimeWitness Finset
namespace DirectFilter
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable (χ : AddChar (ZMod p) ℂ) (prim : χ.IsPrimitive)

def support (f : (ZMod p) → ℂ) : Finset (ZMod p) := univ.filter fun x => f x ≠ 0

def shifted (f : (ZMod p) → ℂ) (u : (ZMod p) → (ZMod p)) (y : (ZMod p)) := ∏ j, f (y+u j)

def move (τ : (ZMod p)) (u : (ZMod p) → (ZMod p)) (j : (ZMod p)) := τ*u j+(1-τ)*j

def works (f : (ZMod p) → ℂ) (τ : (ZMod p)) :=
  ∃ (u : (ZMod p) → (ZMod p)) (k : (ZMod p)), k ≠ 0 ∧
    four χ (shifted f u) k ≠ 0 ∧ four χ (shifted f (move τ u)) k ≠ 0

theorem hit (S : Finset (ZMod p)) (large : p < 2 * S.card) (τ : (ZMod p)) (ht : τ ≠ 0)
    (j : (ZMod p)) : ∃ a ∈ S, τ*a + (1-τ)*j ∈ S := by
  let e (x : (ZMod p)) := τ*x+(1-τ)*j
  have inj : Function.Injective e := fun _ _ h =>
    mul_left_cancel₀ ht (add_right_cancel h)
  have l := card_union_add_card_inter S (S.image e)
  rw [card_image_of_injective _ inj] at l
  have cap := card_le_univ (S ∪ S.image e)
  rw [ZMod.card] at cap
  have hh : 0 < (S ∩ S.image e).card := by omega
  obtain ⟨x,h⟩ := card_pos.mp hh
  obtain ⟨h1,h2⟩ := mem_inter.mp h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h2
  exact ⟨a,ha,h1⟩

theorem covering (S : Finset (ZMod p)) (large : p < 2 * S.card) (τ : (ZMod p))
    (ht : τ ≠ 0) (ht' : τ ≠ 1) :
    ∃ u : (ZMod p) → (ZMod p), (∀ j, u j ∈ S) ∧ (∀ j, move τ u j ∈ S) ∧
      (∀ a ∈ S, ∃ j, u j = a) := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < S.card by omega)
  choose base hbase hi using hit S large τ ht
  let w (j : (ZMod p)) := (b-(1-τ)*j)/τ
  let u (j : (ZMod p)) := if w j ∈ S then w j else base j
  refine ⟨u,?_,?_,?_⟩
  · intro j
    unfold u
    split
    · assumption
    · exact hbase _
  · intro j
    by_cases h : w j ∈ S
    · have e : move τ u j = b := by
        simp only [move,u,if_pos h]
        dsimp [w]
        field_simp
        ring
      rw [e]
      exact hb
    · simp only [move,u,if_neg h]
      exact hi _
  · intro a ha
    let j := (b-τ*a)/(1-τ)
    have he : w j = a := by
      have h : 1-τ ≠ 0 := sub_ne_zero.mpr ht'.symm
      dsimp [w,j]
      field_simp
      ring
    exact ⟨j,by simp [u,he,ha]⟩

theorem support_nonzero {f : (ZMod p) → ℂ} (u : (ZMod p) → (ZMod p)) (hu : ∀ j, u j ∈ support f) :
    shifted f u 0 ≠ 0 := by
  refine prod_ne_zero_iff.mpr ?_
  intro j _
  simpa [support] using hu j

theorem delta {f : (ZMod p) → ℂ} {u : (ZMod p) → (ZMod p)} (hu : ∀ j, u j ∈ support f)
    (covers : ∀ a ∈ support f, ∃ j, u j = a) (w : (ZMod p)) (hw : f w = 0)
    (y : (ZMod p)) (hy : y ≠ 0) : shifted f u y = 0 := by
  by_contra h
  have step : ∀ x, f x ≠ 0 → f (x+y) ≠ 0 := by
    intro x hx
    obtain ⟨j,rfl⟩ := covers x (by simp [support,hx])
    simpa only [add_comm y] using prod_ne_zero_iff.mp h j (mem_univ _)
  have h0 : f (u 0) ≠ 0 := by simpa [support] using hu 0
  have nz := iterate y hy (fun x => f (u 0 + x) ≠ 0) (by simpa using h0)
      (fun x hx => by simpa [add_assoc] using step _ hx) (w-u 0)
  simp [hw] at nz

include prim
theorem sparse (f : (ZMod p) → ℂ) (large : p < 2 * (support f).card)
    (w : (ZMod p)) (hw : f w = 0) (τ : (ZMod p)) (ht : τ ≠ 0) (ht' : τ ≠ 1) : works χ f τ := by
  obtain ⟨u,hu,hv,covers⟩ := covering _ large τ ht ht'
  let v := move τ u
  have no : ¬ ∀ y, shifted f v y = shifted f v 0 := by
    intro h
    apply support_nonzero v hv
    rw [← h (w-v 0)]
    exact prod_eq_zero (mem_univ (0:(ZMod p))) (by simp [hw])
  obtain ⟨k,hk,hv'⟩ := nonconstant_mode χ prim _ no
  refine ⟨u,k,hk,?_,hv'⟩
  unfold four
  rw [sum_eq_single 0]
  · exact mul_ne_zero (char_ne _ _) (support_nonzero u hu)
  · intro y _ hy
    rw [delta hu covers w hw y hy,mul_zero]
  · simp

end
end DirectFilter
