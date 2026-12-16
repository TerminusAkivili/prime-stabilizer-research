/- One-hot projection, square graph and cubic output on amplitudes. -/
import RemovingPoint
open DirectFilter PrimeFourier PrimeWitness Finset

namespace SquareGraph
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def hot (j i : (ZMod p)) : (ZMod p) := if i=j then 1 else 0

theorem hot_sum (j : (ZMod p)) : ∑ i, hot j i = 1 := by simp [hot]

theorem hot_weighted (j : (ZMod p)) (f : (ZMod p) → (ZMod p)) : ∑ i, f i * hot j i = f j := by
  simp [hot,mul_ite]

theorem unique_hot (v : (ZMod p) → (ZMod p)) (binary : ∀ i, v i = 0 ∨ v i = 1)
    (total : ∑ i, v i = 1) : ∃ j, v = hot j := by
  let S := univ.filter (fun i => v i = 1)
  have e (i : (ZMod p)) : v i = if v i = 1 then 1 else 0 := by
    rcases binary i with h|h <;> simp [h]
  have h : (S.card:(ZMod p)) = 1 := by
    calc
      _ = ∑ i, if v i=1 then (1:(ZMod p)) else 0 := (Finset.sum_boole _ _).symm
      _ = ∑ i, v i := sum_congr rfl (fun i _ => (e i).symm)
      _ = 1 := total
  have le : S.card ≤ p := by simpa [ZMod.card] using card_le_univ S
  have hc := one_hot_count p S.card (Fact.out : p.Prime).one_lt le h
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hc
  refine ⟨j,funext (fun i => ?_)⟩
  have he : v i = 1 ↔ i = j := by
    have eh : i ∈ S ↔ i = j := by rw [hj,mem_singleton]
    simpa [S] using eh
  exact (e i).trans (by simp only [he,hot])

def scale (h : (ZMod p) → ℂ) := (h 0)^(p-1)*h 1

theorem hot_weight (h : (ZMod p) → ℂ) (x : (ZMod p)) :
    ∏ i, h (hot x i) = scale h := by
  rw [← prod_erase_mul univ (fun i => h (hot x i)) (mem_univ x)]
  have eq : (∏ i ∈ univ.erase x, h (hot x i)) =
      ∏ _ ∈ univ.erase x, h 0 :=
    prod_congr rfl (fun _ hi => by rw [hot,if_neg (mem_erase.mp hi).1])
  rw [eq]
  simp [scale,hot,card_erase_of_mem,ZMod.card]

def graph (h : (ZMod p) → ℂ) (x y : (ZMod p)) : ℂ :=
  ∑ v : (ZMod p) → (ZMod p),
    if (∑ i, v i) = 1 ∧ (∑ i, i * v i) = x ∧ (∑ i, i^2 * v i) = y then
      ∏ i, h (v i) else 0

theorem graph_eq (h : (ZMod p) → ℂ) (hb : ∀ i, h i ≠ 0 → i = 0 ∨ i = 1)
    (x y : (ZMod p)) : graph h x y = if x^2=y then scale h else 0 := by
  unfold graph
  rw [sum_eq_single (hot x)]
  · rw [hot_sum,hot_weighted x (fun i => i),hot_weighted x (fun i => i^2),hot_weight]
    simp
  · intro v _ hne
    split
    · next hv =>
      by_contra nz
      have bi (i : (ZMod p)) := hb (v i) (prod_ne_zero_iff.mp nz i (mem_univ _))
      obtain ⟨j,rfl⟩ := unique_hot v bi hv.1
      have ex : j = x := (hot_weighted j (fun i => i)).symm.trans hv.2.1
      exact hne (congrArg hot ex)
    · rfl
  · simp

def output (χ : AddChar (ZMod p) ℂ) (h : (ZMod p) → ℂ) (x z t : (ZMod p)) : ℂ :=
  ∑ A, ∑ B, graph h (x+z) A * graph h (x-z) B * χ (t*((A-B)/4))

theorem output_eq (χ : AddChar (ZMod p) ℂ) (odd : p ≠ 2) (h : (ZMod p) → ℂ)
    (hb : ∀ i, h i ≠ 0 → i = 0 ∨ i = 1) (x z t : (ZMod p)) :
    output χ h x z t = scale h ^ 2 * χ (x*z*t) := by
  have two : (2:(ZMod p)) ≠ 0 := by
    have nz : ((2:ℕ):(ZMod p)) ≠ 0 := fun h0 => odd
      ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
       ((ZMod.natCast_eq_zero_iff _ _).mp h0))
    simpa using nz
  have four : (4:(ZMod p)) ≠ 0 := by
    exact (show (4:(ZMod p))=2*2 by norm_num).symm ▸ mul_ne_zero two two
  have eq : t*(((x+z)^2-(x-z)^2)/4)=x*z*t := by field_simp; ring
  unfold output
  simp only [graph_eq h hb,ite_mul,mul_ite,zero_mul,mul_zero,
    sum_ite_eq,mem_univ,ite_true]
  rw [eq,pow_two]


/-- A single finite menu of coefficient arrays. Its guesses are drawn
    from two finite function spaces. Any valid choice gives either the
    zero vector or the cubic phase state, for an entirely arbitrary f. -/
theorem universal_safety (odd : p ≠ 2) (f : (ZMod p) → ℂ) (k : (ZMod p) → (ZMod p))
    (t : (ZMod p) → (ZMod p) → (ZMod p)) (valid : ∀ r, k r ≠ 0) :
    ∃ c : ℂ, ∀ x z w, output ZMod.stdAddChar
      (binaryFilter ZMod.stdAddChar f k t) x z w = c*ZMod.stdAddChar (x*z*w) :=
  ⟨scale _ ^ 2, output_eq ZMod.stdAddChar odd _
    (safe_filter ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar p) f k t valid)⟩

theorem cubic_from_large_support (odd : p ≠ 2) (f : (ZMod p) → ℂ)
    (large : p < 2*(support f).card) (hn : NonPauli ZMod.stdAddChar f) :
    ∃ (k : (ZMod p) → (ZMod p)) (t : (ZMod p) → (ZMod p) → (ZMod p)) (c : ℂ),
      (∀ r, k r ≠ 0) ∧ c ≠ 0 ∧ ∀ x z w,
      output ZMod.stdAddChar (binaryFilter ZMod.stdAddChar f k t) x z w =
        c * ZMod.stdAddChar (x*z*w) := by
  obtain ⟨k,t,valid,h⟩ := successful_filter ZMod.stdAddChar
    (ZMod.isPrimitive_stdAddChar p) odd f large hn
  let g := binaryFilter ZMod.stdAddChar f k t
  have nz : scale g ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((h 0).mpr (Or.inl rfl))) ((h 1).mpr (Or.inr rfl))
  exact ⟨k,t,scale g ^ 2,valid,pow_ne_zero _ nz,
    output_eq _ odd _ (fun i => (h i).mp)⟩

theorem copy_count :
    2 * Fintype.card (ZMod p) * ((univ.erase (0:(ZMod p))).erase 1).card *
      Fintype.card (ZMod p) = 2*p^2*(p-2) := by
  rw [card_erase_of_mem (by simp),card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  rw [Nat.sub_sub]
  ring

end
end SquareGraph
