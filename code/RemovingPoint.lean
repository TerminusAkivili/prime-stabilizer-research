/- The p-copy point-removal lemma, quantified over every odd prime.
   The coefficient convention for a frequency k is χ(y*k). -/
import FilterDense
open PrimeFourier PrimeWitness Finset
namespace DirectFilter
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable (χ : AddChar (ZMod p) ℂ) (prim : χ.IsPrimitive)


def test (f : (ZMod p) → ℂ) (r k : (ZMod p)) (t : (ZMod p) → (ZMod p)) (x : (ZMod p)) : ℂ :=
  direct (fun y => χ (y*k)) f r t x

include prim
theorem reject (f : (ZMod p) → ℂ) (r k : (ZMod p)) (hk : k ≠ 0) (t : (ZMod p) → (ZMod p)) :
    test χ f r k t r = 0 := direct_vanishes _ _ (cancel χ prim _ hk) r t

theorem common_mode (odd : p ≠ 2) (f : (ZMod p) → ℂ)
    (large : p < 2*(support f).card) (hn : NonPauli χ f)
    (τ : (ZMod p)) (ht : τ ≠ 0) (ht' : τ ≠ 1) : works χ f τ := by
  by_cases hf : ∀ y, f y ≠ 0
  · by_cases h : 1+τ = 0
    · have et : τ = -1 := by linear_combination h
      rw [et]
      by_cases hp : p = 3
      · subst p
        exact ternary_case χ prim f hf hn
      · have nz (n : ℕ) (hn : n.Prime) (h : p ≠ n) : (n:(ZMod p)) ≠ 0 :=
          fun h0 => h ((Nat.prime_dvd_prime_iff_eq Fact.out hn).mp
            ((ZMod.natCast_eq_zero_iff n p).mp h0))
        exact cycle_case χ prim f hf hn (by simpa using nz 2 Nat.prime_two odd)
          (by simpa using nz 3 Nat.prime_three hp)
    · exact transpose_case χ prim f hf hn τ ht h
  · push Not at hf
    obtain ⟨w,hw⟩ := hf
    exact sparse χ prim f large w hw τ ht ht'

theorem remove_point (odd : p ≠ 2) (f : (ZMod p) → ℂ)
    (large : p < 2*(support f).card) (hn : NonPauli χ f)
    (r : (ZMod p)) (hr : r ≠ 0) (hr' : r ≠ 1) :
    ∃ (k : (ZMod p)) (t : (ZMod p) → (ZMod p)), k ≠ 0 ∧
       test χ f r k t 0 ≠ 0 ∧ test χ f r k t 1 ≠ 0 ∧ test χ f r k t r = 0 := by
  let τ := (r-1)/r
  have ht : τ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hr') hr
  have ht' : τ ≠ 1 := by
    intro h
    have hh := (div_eq_iff hr).mp h
    exact one_ne_zero (by linear_combination -hh)
  obtain ⟨u,k,hk,h0,h1⟩ := common_mode χ prim odd f large hn τ ht ht'
  let t (j : (ZMod p)) := (j-u j)/r
  have eq (j : (ZMod p)) : j + t j*(0-r) = u j ∧ j + t j*(1-r) = move τ u j :=
    direct_values j r (u j) hr
  have e0 (y j : (ZMod p)) : y+j + t j*(0-r) = y+u j := by rw [add_assoc,(eq j).1]
  have e1 (y j : (ZMod p)) : y+j + t j*(1-r) = y+move τ u j := by rw [add_assoc,(eq j).2]
  refine ⟨k,t,hk,?_,?_,reject χ prim f r k hk t⟩
  · simpa only [test,direct,e0,four,shifted] using h0
  · simpa only [test,direct,e1,four,shifted] using h1

omit prim in
def binaryFilter (f : (ZMod p) → ℂ) (k : (ZMod p) → (ZMod p)) (t : (ZMod p) → (ZMod p) → (ZMod p)) (x : (ZMod p)) : ℂ :=
  ∏ r ∈ (univ.erase (0:(ZMod p))).erase 1, test χ f r (k r) (t r) x

theorem safe_filter (f : (ZMod p) → ℂ) (k : (ZMod p) → (ZMod p)) (t : (ZMod p) → (ZMod p) → (ZMod p))
    (valid : ∀ r, k r ≠ 0) (x : (ZMod p)) (h : binaryFilter χ f k t x ≠ 0) :
    x = 0 ∨ x = 1 :=
  direct_support (fun r y => χ (y*k r)) f t
    (fun r => cancel χ prim _ (valid r)) x h

theorem successful_filter (odd : p ≠ 2) (f : (ZMod p) → ℂ)
    (large : p < 2*(support f).card) (hn : NonPauli χ f) :
    ∃ (k : (ZMod p) → (ZMod p)) (t : (ZMod p) → (ZMod p) → (ZMod p)), (∀ r, k r ≠ 0) ∧
      ∀ x, binaryFilter χ f k t x ≠ 0 ↔ x = 0 ∨ x = 1 := by
  have localTest (r : (ZMod p)) : ∃ k t, k ≠ 0 ∧
      (r ≠ 0 → r ≠ 1 → test χ f r k t 0 ≠ 0 ∧ test χ f r k t 1 ≠ 0) := by
    by_cases h : r ≠ 0 ∧ r ≠ 1
    · obtain ⟨k,t,hk,h0,h1,_⟩ := remove_point χ prim odd f large hn r h.1 h.2
      exact ⟨k,t,hk,fun _ _ => ⟨h0,h1⟩⟩
    · exact ⟨1,fun _ => 0,one_ne_zero,fun h0 h1 => (h ⟨h0,h1⟩).elim⟩
  choose k t hk ht using localTest
  refine ⟨k,t,hk,fun x => ⟨safe_filter χ prim f k t hk x,?_⟩⟩
  intro h
  apply prod_ne_zero_iff.mpr
  intro r hr
  simp at hr
  have e := ht r hr.2 hr.1
  rcases h with rfl|rfl
  · exact e.1
  · exact e.2

end
end DirectFilter
