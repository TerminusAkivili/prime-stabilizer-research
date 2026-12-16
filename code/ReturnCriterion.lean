import ExtendOperators
open Module Finset ComplexConjugate Submodule Polynomial
open scoped InnerProductSpace
namespace AllOutcomes
noncomputable section
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
attribute [local instance] rational rat_tower
variable {ι I J : Type} [Fintype ι] [Fintype I] [Fintype J]
variable (K : Subfield ℂ) (c : ι → ℂ) (t : I → ℂ)

/-- Exact return in the matrix model. The success coordinates share a
    single scale. Each remaining coordinate may be a separate failure
    flag. A common square normalization N will be removed later. -/
def ScaledReturn :=
  ∃ (J : Type) (_ : Fintype J) (A : J → End ℂ (Space ι)) (a : J → ℂ)
    (N : ℕ) (s : I ↪ J) (r : ℂ),
    0<N ∧ r ≠ 0 ∧ (∀ j, A j ∈ operators K ι) ∧ gram A = (N:End ℂ (Space ι)) ∧
    (∀ j, A j (vector c) = a j • vector c) ∧ ∀ i, a (s i) = r*t i

def NormalTest :=
  ∀ i, ∃ z : Multiplier K c, z.val=t i ∧ Normal (V:=hull K c) (rep K c z)

theorem gram_complete (A : J → End ℂ (Space ι)) (N : ℕ) (np : 0 < N)
    (stack : gram A = (N:End ℂ (Space ι))) :
    Complete A (fun _ => (N:ℝ)⁻¹) := by
  intro u v
  have h : ∑ j, ⟪A j u,A j v⟫_ℂ = (N:ℂ)*⟪u,v⟫_ℂ := by
    have e : (gram A) v = (N:ℂ) • v := by
      rw [stack,Nat.cast_smul_eq_nsmul,← nsmul_one]
      simp
    have b := congrArg (fun x => ⟪u,x⟫_ℂ) e
    simpa only [gram,LinearMap.sum_apply,inner_sum,End.mul_apply,
      LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right,inner_smul_right] using b
  rw [← mul_sum,h,Complex.ofReal_inv,Complex.ofReal_natCast,
    inv_mul_cancel_left₀ (by exact_mod_cast np.ne' : (N:ℂ) ≠ 0)]

variable [FiniteDimensional ℚ K]
omit [Fintype I] in
theorem forward (hc : c ≠ 0) (pivot : I) (ht : t pivot=1)
    (stack : ScaledReturn K c t) : NormalTest K c t := by
  obtain ⟨L,fl,A,a,N,s,r,np,rp,mem,gr,ev,eq⟩ := stack
  letI := fl
  let C (j : L) := entries K ⟨A j,mem j⟩
  have e (k : L) (i) : ∑ j, C k i j • c j = a k*c i :=
    (columns K (mem k) (vector c) i).trans (congrArg (fun x : Space ι => x.ofLp i) (ev k))
  have action (k) (x : Space ι) :
      WithLp.toLp 2 (fun i => ∑ j, C k i j • x j) = A k x :=
    PiLp.ext (columns K (mem k) x)
  intro i
  have law := gram_complete A N np gr
  obtain ⟨z,hz,hn⟩ := @necessary K _ _ ι _ c _
    (IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)) ‹FiniteDimensional ℚ K›
    L fl hc C a e (fun _ => (N:ℝ)⁻¹)
    (fun _ => by positivity) (by
      intro u v
      refine (law u v).trans (sum_congr rfl ?_)
      intro j _
      exact congrArg₂ (fun x y : Space ι => (((N:ℝ)⁻¹:ℝ):ℂ) * ⟪x,y⟫_ℂ)
        (action j u).symm (action j v).symm) (s i) (s pivot) (by simpa [eq,ht] using rp)
  refine ⟨z,?_,hn⟩
  rw [hz,eq,eq,ht,mul_one]
  field_simp


theorem reverse_test (hc : c ≠ 0) (cc : ∀ a ∈ K, conj a ∈ K)
    (test : NormalTest K c t) : ScaledReturn K c t := by
  choose z hz hn using test
  let T i := operator K c (z i)
  have ev (i) : T i (vector c) = t i • vector c := by
    exact (eigen K c (z i)).trans (by rw [hz])
  have mem (i) : T i ∈ operators K ι := operator_mem K c cc (z i)
  have mg : gram T ∈ operators K ι := (operators K ι).sum_mem
    (fun i _ => (operators K ι).mul_mem (adjoint_over K cc (mem i)) (mem i))
  have ne : Nontrivial (Space ι) :=
    ⟨vector c,0,fun h => hc (congrArg WithLp.ofLp h)⟩
  obtain ⟨N,pn,J,fj,q,stack,fail⟩ := complete_stack T (vector c) t
    (fun i => extend_normal _ (hn i)) ev (operator_integral K mg)
  letI := fj
  let F (j : J) := aeval (gram T) (q j)
  let a (j : J) := aeval (∑ i, conj (t i)*t i) (q j)
  refine ⟨I ⊕ J,inferInstance,Sum.elim T F,Sum.elim t a,N,
     ⟨Sum.inl,Sum.inl_injective⟩,1,pn,one_ne_zero,?_,?_,?_,fun i => (one_mul _).symm⟩
  · rintro (i|j)
    · exact mem i
    · exact polynomial_over K mg (q j)
  · rw [gram,Fintype.sum_sum_type]
    exact stack
  · rintro (i|j)
    · exact ev i
    · exact fail j

theorem fixed_full (hc : c ≠ 0) (cc : ∀ a ∈ K, conj a ∈ K)
    (pivot : I) (ht : t pivot=1) :
    ScaledReturn K c t ↔ NormalTest K c t :=
  ⟨forward K c t hc pivot ht,reverse_test K c t hc cc⟩

end
end AllOutcomes
#print axioms AllOutcomes.fixed_full
