import NormalReturn
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.InnerProductSpace.PiL2
open FieldReturn Module Finset ComplexConjugate
open scoped InnerProductSpace
namespace AllOutcomes
noncomputable section
variable (K : Type) [Field K] [Algebra K ℂ] {ι : Type} [Fintype ι] (c : ι → ℂ)

/-- Images of the coordinates under K-linear functions on the scalars.
    This description also works for transcendental coordinates. -/
def hull : Submodule ℂ (EuclideanSpace ℂ ι) where
  carrier := {v | ∃ h : ℂ →ₗ[K] ℂ, ∀ i, v i = h (c i)}
  add_mem' := by
    rintro v u ⟨h,e⟩ ⟨g,f⟩
    exact ⟨h+g,fun i => by change v i+u i = h (c i)+g (c i); rw [e,f]⟩
  zero_mem' := ⟨0,fun i => rfl⟩
  smul_mem' := by
    rintro z v ⟨h,e⟩
    exact ⟨z • h,fun i => by change z*v i = z*h (c i); rw [e]⟩

abbrev Multiplier := multipliers (coordinates K c)

theorem finite_field (hc : c ≠ 0) : Module.Finite K (Multiplier K c) := by
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! hall
    exact hc (funext hall)
  let f : Multiplier K c →ₗ[K] coordinates K c := {
    toFun := fun x => ⟨x.val * c i, x.property _ (entry K c i)⟩
    map_add' := by intros; ext; simp [add_mul]
    map_smul' := by intros; ext; simp }
  apply Module.Finite.of_injective f
  intro x y eq
  apply Subtype.ext
  exact mul_right_cancel₀ hi (congrArg Subtype.val eq)

def row (z : Multiplier K c) (i : ι) : ι → K :=
  Classical.choose ((stable_by_rows K c z.val).mp z.property i)

theorem row_spec (z : Multiplier K c) (i : ι) :
    ∑ j, row K c z i j • c j = z.val * c i :=
  Classical.choose_spec ((stable_by_rows K c z.val).mp z.property i)

def eval (v : hull K c) (r : ι → K) := ∑ j, r j • v.val j

theorem read (v : hull K c) (h : ℂ →ₗ[K] ℂ) (e : ∀ i, v.val i = h (c i))
    (r : ι → K) : eval K c v r = h (∑ j, r j • c j) := by
  simp only [eval,e,map_sum,map_smul]

def rep (z : Multiplier K c) : End ℂ (hull K c) where
  toFun v := ⟨WithLp.toLp 2 (fun i => eval K c v (row K c z i)),by
    obtain ⟨h,e⟩ := v.property
    refine ⟨h.comp (LinearMap.mulLeft K z.val),fun i => ?_⟩
    change eval K c v _ = h (z.val * c i)
    rw [read K c v h e,row_spec]⟩
  map_add' x y := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change (∑ j, row K c z i j • (x.val j + y.val j)) =
      eval K c x (row K c z i) + eval K c y (row K c z i)
    simp only [smul_add,sum_add_distrib,eval]
  map_smul' r x := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change (∑ j, row K c z i j • (r * x.val j)) = r * eval K c x (row K c z i)
    simp only [eval,mul_sum,mul_smul_comm]

theorem apply_rep (z : Multiplier K c) (v : hull K c)
    (h : ℂ →ₗ[K] ℂ) (e : ∀ i, v.val i = h (c i)) (i : ι) :
    (rep K c z v).val i = h (z.val * c i) := by
  change eval K c v _ = _
  rw [read K c v h e,row_spec]

theorem lift_rows (z : Multiplier K c) (A : ι → ι → K)
    (hA : ∀ i, ∑ j, A i j • c j = z.val * c i)
    (v : hull K c) (i : ι) :
    (rep K c z v).val i = ∑ j, A i j • v.val j := by
  obtain ⟨h,e⟩ := v.property
  rw [apply_rep K c z v h e]
  exact (read K c v h e (A i) |>.trans (congrArg h (hA i))).symm

def representation : Multiplier K c →+* End ℂ (hull K c) where
  toFun := rep K c
  map_one' := by
    apply LinearMap.ext
    intro v
    obtain ⟨h,e⟩ := v.property
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change (rep K c 1 v).val i = v.val i
    rw [apply_rep K c 1 v h e,e]
    simp
  map_zero' := by
    apply LinearMap.ext
    intro v
    obtain ⟨h,e⟩ := v.property
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change (rep K c 0 v).val i = 0
    rw [apply_rep K c 0 v h e]
    simp
  map_add' x y := by
    apply LinearMap.ext
    intro v
    obtain ⟨h,e⟩ := v.property
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change (rep K c (x+y) v).val i = (rep K c x v).val i + (rep K c y v).val i
    simp only [apply_rep K c _ v h e,IntermediateField.coe_add,add_mul,map_add]
  map_mul' x y := by
    apply LinearMap.ext
    intro v
    obtain ⟨h,e⟩ := v.property
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change (rep K c (x*y) v).val i = (rep K c x (rep K c y v)).val i
    rw [apply_rep K c (x*y) v h e,
      apply_rep K c x _ (h.comp (LinearMap.mulLeft K y.val)) (apply_rep K c y v h e)]
    change h (x.val*y.val*c i) = h (y.val*(x.val*c i))
    rw [mul_comm x.val,mul_assoc]


def synth (u : ι → ℂ) : (ι → K) →ₗ[K] ℂ where
  toFun r := ∑ j, r j • u j
  map_add' := by intros; simp [add_smul,sum_add_distrib]
  map_smul' := by intros; simp [smul_sum,mul_smul]

theorem constraints (u : EuclideanSpace ℂ ι) :
    u ∈ hull K c ↔ ∀ r : ι → K, (∑ j, r j • c j)=0 → (∑ j, r j • u j)=0 := by
  classical
  constructor
  · rintro ⟨h,e⟩ r zero
    have v := congrArg h zero
    simp only [map_sum,map_smul,map_zero] at v
    simp only [e,v]
  intro h
  let f := synth K c
  let g := synth K u.ofLp
  let p := f.codRestrict f.range (fun x => ⟨x,rfl⟩)
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by
      rintro ⟨_,r,h'⟩
      exact ⟨r,Subtype.ext h'⟩))
  obtain ⟨T,hT⟩ := (g.comp s).exists_extend
  have e (r) : T (f r) = g r := by
    have v : p (s (p r)) = p r := LinearMap.congr_fun hs (p r)
    have vv : f (s (p r)) = f r := congrArg Subtype.val v
    have b : g (s (p r)-r) = 0 := h _ (show f (s (p r)-r) = 0 by rw [map_sub,vv,sub_self])
    rw [map_sub,sub_eq_zero] at b
    exact (LinearMap.congr_fun hT (p r)).trans b
  refine ⟨T,fun i => ?_⟩
  simpa [f,g,synth,Pi.single_apply,ite_smul] using (e (Pi.single i 1)).symm

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 500000
attribute [local instance] rational rat_tower
def Normal {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : End ℂ V) := IsStarNormal T
variable [Algebra ℚ K] [IsScalarTower ℚ K ℂ]

theorem ring_normal {L V J : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [Fintype J] (ρ : L →+* End ℂ V) (a : J → L) (i j : J) (hj : a j ≠ 0)
    (w : J → ℝ) (law : Complete (fun k => ρ (a k)) w) (pos : ∀ k, 0 < w k) :
    Normal (ρ (a i/a j)) := by
  let φ : L →ₐ[ℚ] End ℂ V := {
    __ := ρ
    commutes' := fun r => DFunLike.congr_fun (RingHom.ext_rat
      (ρ.comp (algebraMap ℚ L)) (algebraMap ℚ _)) r }
  exact normal_ratio φ a i j hj law pos

variable [FiniteDimensional ℚ K] {J : Type} [Fintype J]

theorem on_hull (hc : c ≠ 0) (l : J → Multiplier K c) (w : J → ℝ) (pos : ∀ k, 0 < w k)
    (complete : Complete (V:=hull K c) (fun k => representation K c (l k)) w)
    (i j : J) (hj : l j ≠ 0) :
    Normal (V:=hull K c) (representation K c (l i/l j)) := by
  letI := finite_field K c hc
  letI : Module.Finite ℚ (Multiplier K c) := Module.Finite.trans K _
  have u := ring_normal (V:=hull K c) (L:=Multiplier K c) (representation K c) l i j hj w
  apply u
  · intro x y
    exact complete x y
  · exact pos

/-- Weighted completeness and exact return on every fine-grained
    record imply normality on the rational hull. The matrices in
    this statement are defined on the entire catalyst register. -/
theorem necessary (hc : c ≠ 0) (A : J → ι → ι → K) (a : J → ℂ)
    (returns : ∀ k i, ∑ j, A k i j • c j = a k*c i)
    (w : J → ℝ) (pos : ∀ k, 0 < w k)
    (law : ∀ u v : EuclideanSpace ℂ ι,
      ⟪u,v⟫_ℂ = ∑ k, (w k:ℂ) * ⟪WithLp.toLp 2 (fun i => ∑ j, A k i j • u j),
        WithLp.toLp 2 (fun i => ∑ j, A k i j • v j)⟫_ℂ)
    (i j : J) (hj : a j ≠ 0) :
    ∃ z : Multiplier K c, z.val = a i/a j ∧ Normal (V:=hull K c) (rep K c z) := by
  let l (k : J) : Multiplier K c := ⟨a k,(stable_by_rows K c _).mpr
    (fun t => ⟨A k t,returns k t⟩)⟩
  have h (k : J) (u : hull K c) : (representation K c (l k) u).val =
      WithLp.toLp 2 (fun i => ∑ j, A k i j • u.val j) :=
    PiLp.ext (fun i => lift_rows K c (l k) (A k) (returns k) u i)
  have complete : Complete (V:=hull K c) (fun k => representation K c (l k)) w := by
    intro u v
    change ⟪u.val,v.val⟫_ℂ = ∑ k, (w k:ℂ) *
      ⟪(representation K c (l k) u).val,(representation K c (l k) v).val⟫_ℂ
    simp only [h]
    exact law _ _
  refine ⟨l i/l j,rfl,on_hull K c hc l w pos complete i j ?_⟩
  intro e
  exact hj (congrArg (fun u : Multiplier K c => u.val) e)

end
end AllOutcomes
#print axioms AllOutcomes.necessary
