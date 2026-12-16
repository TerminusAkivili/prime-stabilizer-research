/- The projective matrix problem for exact conversion with a catalyst.
   B may be the field of the source ratios or a fixed field of gates.
   No hypothesis on the algebraicity of the catalyst is made. -/
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
open Module Submodule IntermediateField

namespace FieldReturn
noncomputable section

variable (B : Type*) [Field B] {F : Type*} [Field F] [Algebra B F]
  {ι α : Type*} [Fintype ι]

/-- Rows of one unnormalized successful branch, with one common
    proportionality factor for every coordinate. -/
def Returns (c : ι → F) (target : α → F) : Prop :=
  ∃ (r : F) (_ : r ≠ 0) (A : α → ι → ι → B),
    ∀ a i, ∑ j, A a i j • c j = r * target a * c i

variable {B}

def Stable (V : Submodule B F) (z : F) : Prop :=
  ∀ x ∈ V, z * x ∈ V

theorem inverse_stable {V : Submodule B F} [Module.Finite B V]
    {z : F} (hz : Stable V z) : Stable V z⁻¹ := by
  by_cases h : z = 0
  · intro x _
    simp [h]
  let f : V →ₗ[B] V := {
    toFun := fun x => ⟨z * x.val, hz _ x.property⟩
    map_add' := by intros; ext; simp [mul_add]
    map_smul' := by intros; ext; simp }
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    exact mul_left_cancel₀ h (congrArg Subtype.val eq)
  intro x hx
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.mp inj (⟨x,hx⟩ : V)
  have e : z * u.val = x := congrArg Subtype.val hu
  rw [← e, inv_mul_cancel_left₀ h]
  exact u.property

def multipliers (V : Submodule B F) [Module.Finite B V] : IntermediateField B F where
  carrier := {z | Stable V z}
  add_mem' := by
    intro a b ha hb x hx
    rw [add_mul]
    exact V.add_mem (ha x hx) (hb x hx)
  mul_mem' := by
    intro a b ha hb x hx
    rw [mul_assoc]
    exact ha _ (hb x hx)
  one_mem' := by intro x hx; simpa using hx
  zero_mem' := by intro x _; simp
  algebraMap_mem' := by
    intro a x hx
    rw [← Algebra.smul_def]
    exact V.smul_mem a hx
  inv_mem' := fun _ h => inverse_stable h

variable (B)
def coordinates (c : ι → F) := span B (Set.range c)

instance coordinate_finite (c : ι → F) : Module.Finite B (coordinates B c) :=
  Module.Finite.span_of_finite B (Set.finite_range c)

omit [Fintype ι] in
theorem entry (c : ι → F) (i : ι) : c i ∈ coordinates B c :=
  subset_span (Set.mem_range_self i)

theorem stable_by_rows (c : ι → F) (z : F) :
    z ∈ multipliers (coordinates B c) ↔
    ∀ i, ∃ row : ι → B, ∑ j, row j • c j = z*c i := by
  constructor
  · intro hz i
    exact (Submodule.mem_span_range_iff_exists_fun B).mp (hz _ (entry B c i))
  · intro rows x hx
    change x ∈ span B (Set.range c) at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact (Submodule.mem_span_range_iff_exists_fun B).mpr (rows i)
    | zero => simp
    | add x y _ _ h k => simpa only [mul_add] using (coordinates B c).add_mem h k
    | smul a x _ h =>
      rw [mul_smul_comm]
      exact (coordinates B c).smul_mem a h

theorem fixed_catalyst (c : ι → F) (target : α → F) (pivot : α)
    (unit : target pivot = 1) :
    Returns B c target ↔ ∀ a, target a ∈ multipliers (coordinates B c) := by
  constructor
  · rintro ⟨r,hr,A,hA⟩
    let E := multipliers (coordinates B c)
    have h (a) : r * target a ∈ E := (stable_by_rows B c _).mpr
      (fun i => ⟨A a i, hA a i⟩)
    have h0 : r ∈ E := by simpa [unit] using h pivot
    intro a
    simpa [inv_mul_cancel_left₀ hr] using E.mul_mem (E.inv_mem h0) (h a)
  · intro h
    have f (a : α) := (stable_by_rows B c (target a)).mp (h a)
    choose A ha using f
    exact ⟨1,one_ne_zero,A,fun a i => by simpa using ha a i⟩


theorem rank_coordinates (c : ι → F) :
    finrank B (coordinates B c) ≤ Fintype.card ι := by
  classical
  exact (finrank_span_le_card (R := B) (Set.range c)).trans
    (by rw [Set.toFinset_card]; exact Fintype.card_range_le c)

theorem degree_bound (c : ι → F) (hc : c ≠ 0) (target : α → F) (pivot : α)
    (unit : target pivot = 1) (h : Returns B c target) :
    let L := IntermediateField.adjoin B (Set.range target)
    Module.Finite B L ∧ finrank B L ≤ Fintype.card ι := by
  let L := IntermediateField.adjoin B (Set.range target)
  have sub : L ≤ multipliers (coordinates B c) := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨a,rfl⟩
    exact (fixed_catalyst B c target pivot unit).mp h a
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! hall
    exact hc (funext hall)
  let f : L →ₗ[B] coordinates B c := {
    toFun := fun x => ⟨x.val * c i, sub x.property _ (entry B c i)⟩
    map_add' := by intros; ext; simp [add_mul]
    map_smul' := by intros; ext; simp }
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    exact mul_right_cancel₀ hi (congrArg Subtype.val eq)
  exact ⟨Module.Finite.of_injective f inj,
         (LinearMap.finrank_le_finrank_of_injective inj).trans (rank_coordinates B c)⟩

theorem padded_basis (L : IntermediateField B F) [Module.Finite B L] (D : ℕ)
    (size : finrank B L ≤ D) :
    ∃ c : Fin D → F, c ≠ 0 ∧ ∀ x : F, x ∈ coordinates B c ↔ x ∈ L := by
  let b := Module.finBasis B L
  let c : Fin D → F := fun i =>
    if h : i.val < finrank B L then (b ⟨i.val,h⟩).val else 0
  have represent (x : L) : x.val ∈ coordinates B c := by
    have H : (∑ i, (b.repr x) i • (b i).val) = x.val := by
      have e := congrArg L.val.toLinearMap (b.sum_repr x)
      simp only [map_sum, map_smul] at e
      exact e
    rw [← H]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    have e : c (i.castLE size) = (b i).val := by simp [c]
    rw [← e]
    exact entry B c _
  have hn : c ≠ 0 := by
    intro he
    have h := represent 1
    rw [he] at h
    obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp h
    simp at hu
  refine ⟨c,hn,fun x => ⟨?_,fun hx => represent ⟨x,hx⟩⟩⟩
  intro hx
  change x ∈ span B (Set.range c) at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    dsimp [c]
    split
    · exact Subtype.property _
    · exact L.zero_mem
  | zero => exact L.zero_mem
  | add x y _ _ h k => exact L.add_mem h k
  | smul a x _ h => exact L.toSubalgebra.smul_mem h a

/-- Excluding infinite extensions explicitly is essential, since mathlib
    uses zero for the finrank of an infinite-dimensional vector space. -/
theorem selectable_catalyst (target : α → F) (pivot : α) (unit : target pivot = 1)
    (D : ℕ) :
    (∃ c : Fin D → F, c ≠ 0 ∧ Returns B c target) ↔
    (let L := IntermediateField.adjoin B (Set.range target)
     Module.Finite B L ∧ finrank B L ≤ D) := by
  constructor
  · rintro ⟨c,hc,h⟩
    simpa using degree_bound B c hc target pivot unit h
  · rintro ⟨hfin,size⟩
    let L := IntermediateField.adjoin B (Set.range target)
    letI : Module.Finite B L := hfin
    obtain ⟨c,hc,hV⟩ := padded_basis B L D size
    refine ⟨c,hc,(fixed_catalyst B c target pivot unit).mpr ?_⟩
    intro a x hx
    apply (hV _).mpr
    exact L.mul_mem (IntermediateField.subset_adjoin B _ (Set.mem_range_self a)) ((hV _).mp hx)


theorem no_catalyst (target : α → F) (pivot : α) (unit : target pivot = 1) :
    Returns B (fun _ : Unit => (1:F)) target ↔
    ∀ a, target a ∈ Set.range (algebraMap B F) := by
  rw [fixed_catalyst B _ _ pivot unit]
  constructor
  · intro h a
    obtain ⟨row,e⟩ := (stable_by_rows B _ _).mp (h a) ()
    refine ⟨row (),?_⟩
    simpa [Algebra.smul_def] using e
  · intro h a
    obtain ⟨v,hv⟩ := h a
    apply (stable_by_rows B _ _).mpr
    intro _
    exact ⟨fun _ => v,by simp [Algebra.smul_def,hv]⟩

theorem rescale (target : α → F) (c : ι → F) (u : F) (hu : u ≠ 0) :
    Returns B (fun i => u*c i) target ↔ Returns B c target := by
  constructor
  · rintro ⟨r,hr,A,H⟩
    refine ⟨r,hr,A,fun a i => ?_⟩
    apply mul_left_cancel₀ hu
    rw [Finset.mul_sum, mul_left_comm u (r * target a)]
    simpa only [mul_smul_comm] using H a i
  · rintro ⟨r,hr,A,H⟩
    refine ⟨r,hr,A,fun a i => ?_⟩
    simpa only [Finset.mul_sum, mul_smul_comm, mul_left_comm u (r * target a)]
      using congrArg (u * ·) (H a i)

end
end FieldReturn
