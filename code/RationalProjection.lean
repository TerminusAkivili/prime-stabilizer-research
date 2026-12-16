import EmbeddingTest
open Module Finset ComplexConjugate Submodule
open scoped InnerProductSpace
namespace AllOutcomes
noncomputable section
variable (K : Subfield ℂ) {ι : Type} [Fintype ι] (c : ι → ℂ)


def over (v : EuclideanSpace ℂ ι) := ∀ i, v i ∈ K

def projectCoords (t : ℂ →ₗ[K] K) (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i => (t (x i)).val)

theorem in_hull (t : ℂ →ₗ[K] K) {x : EuclideanSpace ℂ ι} (hx : x ∈ hull K c) :
    projectCoords K t x ∈ hull K c := by
  obtain ⟨h,he⟩ := hx
  refine ⟨(Algebra.linearMap K ℂ).comp (t.comp h),fun i => ?_⟩
  change (t (x i)).val = (t (h (c i))).val
  rw [he]

theorem total {z : EuclideanSpace ℂ ι}
    (hs : ∀ x ∈ hull K c, over K x → ⟪x,z⟫_ℂ = 0) :
    z ∈ (hull K c)ᗮ := by
  classical
  rw [mem_orthogonal]
  intro x hx
  let b := Basis.ofVectorSpace K ℂ
  let S := univ.biUnion (fun i => (b.repr (x i)).support)
  have full (i : ι) : (b.repr (x i)).support ⊆ S :=
    subset_biUnion_of_mem (fun i => (b.repr (x i)).support) (mem_univ i)
  have eq : ∑ j ∈ S, b j • projectCoords K (b.coord j) x = x := by
    apply PiLp.ext
    intro i
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    have decomp := b.linearCombination_repr (x i)
    rw [Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset _ (full i) _
      (by intros; simp)] at decomp
    refine Eq.trans ?_ decomp
    apply sum_congr rfl
    intro j _
    change b j * (b.coord j (x i)).val = (b.repr (x i) j).val * b j
    rw [Basis.coord_apply,mul_comm]
  rw [← eq,sum_inner]
  exact sum_eq_zero (fun j _ => by
    rw [inner_smul_left,hs _ (in_hull K c _ hx) (fun i => (b.coord j (x i)).property),mul_zero])

omit [Fintype ι] in
theorem retraction (t : ℂ →ₗ[K] K) (ht : t 1 = 1) {x : EuclideanSpace ℂ ι}
    (hx : over K x) : projectCoords K t x = x := by
  apply PiLp.ext
  intro i
  let a : K := ⟨x i,hx i⟩
  have b : t (a • (1:ℂ)) = a := by rw [map_smul,ht,smul_eq_mul,mul_one]
  rw [show a • (1:ℂ) = x i from mul_one _] at b
  exact congrArg Subtype.val b

variable (cc : ∀ a ∈ K, conj a ∈ K)
include cc
theorem orthog (t : ℂ →ₗ[K] K) {x z : EuclideanSpace ℂ ι}
    (hx : over K x) (hz : ⟪x,z⟫_ℂ = 0) :
    ⟪x,projectCoords K t z⟫_ℂ = 0 := by
  let a (i : ι) : K := ⟨conj (x i),cc _ (hx i)⟩
  have h : ∑ i, a i • z i = (0:ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct] at hz
    refine Eq.trans ?_ hz
    exact sum_congr rfl (fun i _ => mul_comm _ _)
  have e := congrArg t h
  rw [map_sum,map_zero] at e
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  have g := congrArg (algebraMap K ℂ) e
  simp only [map_sum,map_zero,map_smul,smul_eq_mul,map_mul] at g
  refine Eq.trans ?_ g
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem projected {x : EuclideanSpace ℂ ι} (hx : over K x) :
    over K ((hull K c).starProjection x) := by
  obtain ⟨t,ht⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:ℂ) ≠ 0)
  let y := (hull K c).starProjection x
  have hy : y ∈ hull K c := ((hull K c).orthogonalProjection x).property
  have hm : x-y ∈ (hull K c)ᗮ := sub_starProjection_mem_orthogonal _
  have h : projectCoords K t (x-y) ∈ (hull K c)ᗮ :=
    total K c (fun v hv over => orthog K cc t over ((mem_orthogonal _ _).mp hm v hv))
  have e : projectCoords K t (x-y) = x-projectCoords K t y := by
    have sub : projectCoords K t (x-y) = projectCoords K t x-projectCoords K t y := by
      apply PiLp.ext
      intro i
      exact congrArg Subtype.val (map_sub t (x i) (y i))
    rw [sub,retraction K t ht hx]
  rw [e] at h
  have z : y-projectCoords K t y ∈ (hull K c)ᗮ := by
    simpa using (hull K c)ᗮ.sub_mem h hm
  have self := (mem_orthogonal _ _).mp z _ ((hull K c).sub_mem hy (in_hull K c t hy))
  have eq := sub_eq_zero.mp ((inner_self_eq_zero (𝕜:=ℂ)).mp self)
  change over K y
  rw [eq]
  exact fun i => (t (y i)).property

end
end AllOutcomes
