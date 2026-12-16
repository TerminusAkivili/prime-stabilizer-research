/- The full-support transposition, three-cycle and ternary filters. -/
import FilterSupport
open PrimeFourier PrimeWitness Finset
namespace DirectFilter
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable (χ : AddChar (ZMod p) ℂ) (prim : χ.IsPrimitive)

theorem changed_product (f : (ZMod p) → ℂ) (hf : ∀ y, f y ≠ 0)
    (u : (ZMod p) → (ZMod p)) (s : Finset (ZMod p)) (same : ∀ j ∉ s, u j = j) (y : (ZMod p)) :
    shifted f u y = (∏ j, f j) *
       ((∏ j ∈ s, f (y + u j)) / (∏ j ∈ s, f (y+j))) := by
  have fact : (∏ j, f j) = ∏ j, f (y+j) :=
    (Equiv.prod_comp (Equiv.addLeft y) f).symm
  have hC : (∏ j ∈ sᶜ, f (y + u j)) = ∏ j ∈ sᶜ, f (y+j) :=
    prod_congr rfl (fun j h => by rw [same j (mem_compl.mp h)])
  have hn : (∏ j ∈ s, f (y+j)) ≠ 0 := prod_ne_zero_iff.mpr (fun _ _ => hf _)
  rw [shifted,← prod_mul_prod_compl s (fun j => f (y + u j)),hC,
      fact,← prod_mul_prod_compl s (fun j => f (y+j))]
  field_simp

theorem unchanged_move (τ : (ZMod p)) (u : (ZMod p) → (ZMod p)) {j} (e : u j = j) :
    move τ u j = j := by rw [move,e]; ring

include prim

theorem same_mode (f : (ZMod p) → ℂ) (hf : ∀ x, f x ≠ 0) (τ : (ZMod p)) (u : (ZMod p) → (ZMod p))
    (g : (ZMod p) → ℂ) (ng : ¬ ∀ y, g y = g 0)
    (hu : ∀ y, shifted f u y = (∏ j, f j) * g y)
    (hv : ∀ y, shifted f (move τ u) y = (∏ j, f j) * g y) :
    works χ f τ := by
  obtain ⟨k,hk,hg⟩ := nonconstant_mode χ prim g ng
  have nz : (∏ j, f j) ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => hf j)
  refine ⟨u,k,hk,?_,?_⟩
  · rw [funext hu,scaled]; exact mul_ne_zero nz hg
  · rw [funext hv,scaled]; exact mul_ne_zero nz hg

theorem transpose_case (f : (ZMod p) → ℂ) (hf : ∀ y, f y ≠ 0) (hn : NonPauli χ f)
    (τ : (ZMod p)) (ht : τ ≠ 0) (hp : 1+τ ≠ 0) : works χ f τ := by
  let c := 1/(1+τ)
  let d := τ/(1+τ)
  have hc : c ≠ 0 := div_ne_zero one_ne_zero hp
  have hd : d ≠ 0 := div_ne_zero ht hp
  let u (j : (ZMod p)) := if j=0 then c else if j=1 then d else j
  have vals : c+d=1 ∧ τ*c+(1-τ)*0=d ∧ τ*d+(1-τ)*1=c :=
    transposition τ hp
  have h0 : move τ u 0 = d := by simpa [move,u] using vals.2.1
  have h1 : move τ u 1 = c := by simpa [move,u] using vals.2.2
  have same : ∀ j ∉ ({0,1} : Finset (ZMod p)), u j = j := by
    intro j hj
    simp at hj
    simp [u,hj.1,hj.2]
  refine same_mode χ prim f hf τ u (ratio f c d)
    (nonconstant_ratio χ prim f hf hn hc hd) ?_ ?_
  · intro y
    rw [changed_product f hf u _ same]
    simp [u,ratio,add_assoc,vals.1]
  · intro y
    rw [changed_product f hf _ _ (fun j hj => unchanged_move τ u (same j hj))]
    simp [h0,h1,ratio,add_assoc,vals.1,mul_comm]

theorem cycle_case (f : (ZMod p) → ℂ) (hf : ∀ y, f y ≠ 0) (hn : NonPauli χ f)
    (h2 : (2:(ZMod p)) ≠ 0) (h3 : (3:(ZMod p)) ≠ 0) : works χ f (-1) := by
  let u (j : (ZMod p)) := if j=0 then 1 else if j=1 then -1 else if j=2 then 3 else j
  have h21 : (2:(ZMod p)) ≠ 1 := by intro h; exact one_ne_zero (by linear_combination h)
  have same : ∀ j ∉ ({0,1,2} : Finset (ZMod p)), u j = j := by
    intro j hj
    simp at hj
    simp [u,hj.1,hj.2.1,hj.2.2]
  let g (y : (ZMod p)) := (ratio f 1 3 (y-1))⁻¹
  have ng : ¬ ∀ y, g y = g 0 := by
    intro h
    apply nonconstant_ratio χ prim f hf hn one_ne_zero h3
    intro y
    have e := inv_injective ((h (y+1)).trans (h (0+1)).symm)
    simpa using e
  have h0 : move (-1) u 0 = -1 := by simp [move,u]
  have h1 : move (-1) u 1 = 3 := by simp [move,u]; ring
  have h2' : move (-1) u 2 = 1 := by simp [move,u,h2,h21]; ring
  have formula (y : (ZMod p)) : g y = f (y-1)*f (y+3)/(f y*f (y+2)) := by
    unfold g ratio
    rw [sub_add_cancel,show y-1+3=y+2 by ring,inv_div]
  have h12 : (1:(ZMod p)) ≠ 2 := h21.symm
  have h02 : (0:(ZMod p)) ≠ 2 := h2.symm
  refine same_mode χ prim f hf (-1) u g ng ?_ ?_
  · intro y
    rw [changed_product f hf u _ same,formula]
    simp [u,h2,h21,h12,h02,sub_eq_add_neg]
    field_simp [hf]
    exact Or.inl trivial
  · intro y
    rw [changed_product f hf _ _ (fun j hj => unchanged_move _ u (same j hj)),formula]
    simp [h0,h1,h2',h12,h02,sub_eq_add_neg]
    field_simp [hf]
    exact Or.inl trivial


omit prim
end

noncomputable section
local notation "Q₃" => ZMod 3

theorem ternary_case (χ : AddChar Q₃ ℂ) (prim : χ.IsPrimitive)
    (f : Q₃ → ℂ) (hf : ∀ y, f y ≠ 0) (hn : NonPauli χ f) :
    works χ f (-1) := by
  let u (j : Q₃) := if j=0 then 1 else j
  let g (y : Q₃) := f (y+1) / f y
  let h (y : Q₃) := f (y+ -1) / f y
  have recip (y : Q₃) : g y * h (y+1) = 1 := by
    unfold g h
    rw [add_neg_cancel_right]
    field_simp [hf]
  have ng : ∀ (k : Q₃) (c : ℂ), ¬ ∀ y, g y = c * χ (y*k) := by
    intro k c h'
    exact hn 1 one_ne_zero k c (fun y => (div_eq_iff (hf y)).mp (h' y))
  obtain ⟨k,hk,hg,hh⟩ := ternary_modes χ prim g h recip ng
  have nz : (∏ j, f j) ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => hf j)
  have same : ∀ j ∉ ({0} : Finset Q₃), u j = j := by
    intro j hj
    simp at hj
    simp [u,hj]
  have hu (y : Q₃) : shifted f u y = (∏ j, f j)*g y := by
    rw [changed_product f hf _ _ same]
    simp [u,g]
  have hv (y : Q₃) : shifted f (move (-1) u) y = (∏ j, f j)*h y := by
    rw [changed_product f hf _ _ (fun j hj => unchanged_move _ u (same j hj))]
    simp [move,u,h]
  refine ⟨u,k,hk,?_,?_⟩
  · rw [funext hu,scaled]; exact mul_ne_zero nz hg
  · rw [funext hv,scaled]; exact mul_ne_zero nz hh
end
end DirectFilter
