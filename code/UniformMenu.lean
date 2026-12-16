import PauliLine
import RankTransfer
open AffinePhase PrimeFourier RankTransfer Finset PauliLine
namespace Postselect
noncomputable section
variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

theorem commute {f : V → ℂ} {u v : V} {l m : V →ₗ[ZMod p] ZMod p} {c d : ℂ}
    (nz : f ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (a : Mode f u l c) (b : Mode f v m d) : l v=m u := by
  obtain ⟨o,ho⟩ := Function.ne_iff.mp nz
  change f o ≠ 0 at ho
  have ne := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc hd)
    (char_ne ZMod.stdAddChar (l o))) (char_ne ZMod.stdAddChar (m o))) ho
  have h : f (o+v+u)=f (o+u+v) := by rw [add_right_comm]
  rw [a (o+v),b o,b (o+u),a o,map_add l,map_add m,AddChar.map_add_eq_mul,
    AddChar.map_add_eq_mul] at h
  apply ZMod.injective_stdAddChar
  apply mul_left_cancel₀ ne
  linear_combination h

theorem branch_continuous {A : Type} [AddCommGroup A] [Module (ZMod p) A]
    {n : ℕ} {g : (V → ℂ) → A → ℂ} (b : Branch p V n g) :
    ∀ a, Continuous (fun f => g f a) := by
  induction b with
  | read => exact fun _ => continuous_apply _
  | phase _ _ _ _ _ ih => exact fun a => continuous_const.mul (ih a)
  | check x y _ _ _ ih =>
    intro a
    by_cases h : x a=y a
    · simpa only [if_pos h] using ih a
    · simp only [if_neg h]; exact continuous_const
  | tensor _ _ ih jh => exact fun a => (ih a).mul (jh a)
  | family _ _ _ ih => exact fun a => continuous_finset_prod _ (fun j _ => ih j a)
  | contract _ _ ih => exact fun a => continuous_finset_sum _ (fun y _ => ih (a,y))

theorem extraction (odd : p ≠ 2) [Finite V] :
    Finite (Plan p V) ∧
    (∀ s : Plan p V, Branch p V (2*p^2*(p-2)) (play s)) ∧
    (∀ (s : Plan p V) (f : V → ℂ), ∃ c : ℂ, ∀ z : Triple p, play s f z = c * cubic z) ∧
    (∀ f : V → ℂ, f ≠ 0 → ¬Ray p f →
      ∃ (s : Plan p V) (c : ℂ), c ≠ 0 ∧ ∀ z : Triple p, play s f z = c * cubic z) := by
  obtain ⟨ht,count,safe,success⟩ := exact_concentration (V:=V) odd
  exact ⟨ht,count,safe,fun f nz no => success f nz (mt to_ray no)⟩

variable [Fintype V]
open scoped Classical
def yieldOn (weight : Plan p V → ℝ) (f : V → ℂ) :=
  ∑ s : Plan p V, weight s * mass (play s f)

/-- The weights can include any fixed positive probability of choosing
    each plan and its squared physical normalization. -/
theorem uniform (odd : p ≠ 2) (weight : Plan p V → ℝ) (hw : ∀ s, 0 < weight s)
    (S : Set (V → ℂ)) (compact : IsCompact S)
    (good : ∀ f ∈ S, f ≠ 0 ∧ ¬Ray p f) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ ∀ f ∈ S, q ≤ yieldOn weight f := by
  by_cases h : S.Nonempty
  · have cont : Continuous (yieldOn weight) := by
      apply continuous_finset_sum
      intro s _
      apply continuous_const.mul
      exact continuous_finset_sum _ (fun z _ => ((branch_continuous (number s) z).norm).pow 2)
    obtain ⟨f,hf,minimal⟩ := compact.exists_isMinOn h cont.continuousOn
    obtain ⟨s,c,hc,out⟩ := (extraction odd).2.2.2 f (good f hf).1 (good f hf).2
    have hp : 0 < yieldOn weight f := by
      refine sum_pos' (fun j _ => mul_nonneg (hw j).le (mass_nonneg _))
        ⟨s,mem_univ s,mul_pos (hw s) ?_⟩
      refine sum_pos' (fun _ _ => sq_nonneg _) ⟨0,mem_univ 0,?_⟩
      rw [out]
      exact pow_pos (norm_pos_iff.mpr (mul_ne_zero hc (char_ne _ _))) _
    refine ⟨min 1 (yieldOn weight f),lt_min zero_lt_one hp,min_le_left _ _,?_⟩
    exact fun y hy => (min_le_right _ _).trans (minimal hy)
  · exact ⟨1,zero_lt_one,le_rfl,fun f hf => False.elim (h ⟨f,hf⟩)⟩

end
end Postselect
#print axioms Postselect.extraction
#print axioms Postselect.uniform
