import ReturnCriterion
open Module Finset ComplexConjugate Submodule Polynomial
open scoped InnerProductSpace
namespace AllOutcomes
noncomputable section
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
attribute [local instance] rational rat_tower
variable {ι I J : Type} [Fintype ι] [Fintype I] [Fintype J]
variable (K : Subfield ℂ) (c : ι → ℂ) (t : I → ℂ)

def IntegralReturn (R : Subring ℂ) :=
  ∃ (J : Type) (_ : Fintype J) (A : J → End ℂ (Space ι)) (a : J → ℂ)
    (s : I ↪ J) (r : ℂ), r ≠ 0 ∧
    (∀ j, A j ∈ operators K ι) ∧
    (∀ j i l, A j (EuclideanSpace.basisFun ι ℂ l) i ∈ R) ∧
    gram A = 1 ∧
    (∀ j, A j (vector c) = a j • vector c) ∧ ∀ i, a (s i) = r*t i

variable (R : Subring ℂ)

theorem clear_all (f : J → ℂ) (h : ∀ j, f j ∈ K)
    (clear : ∀ a ∈ K, ∃ d : ℕ, 0 < d ∧ (d:ℂ)*a ∈ R) :
    ∃ d : ℕ, 0 < d ∧ ∀ j, (d:ℂ)*f j ∈ R := by
  choose d hd he using fun j => clear (f j) (h j)
  refine ⟨∏ j, d j,prod_pos (fun i _ => hd i),fun j => ?_⟩
  obtain ⟨k,hk⟩ := dvd_prod_of_mem d (mem_univ j)
  rw [hk,Nat.cast_mul,mul_comm (d j:ℂ),mul_assoc]
  exact R.mul_mem (show (k:ℂ) ∈ R by simp) (he j)

theorem pad_gram (A : J → End ℂ (Space ι)) (N d m b : ℕ)
    (h : gram A = (N:End ℂ (Space ι))) (hb : b ≠ 0) (eq : d^2*N+m=b^2) :
    gram (Sum.elim (fun j => ((d:ℂ)/(b:ℂ)) • A j)
      (fun _ : Fin m => (b:ℂ)⁻¹ • (1:End ℂ (Space ι)))) = 1 := by
  have g (a : ℂ) (T : End ℂ (Space ι)) :
      star (a • T)*(a • T) = (conj a*a) • (star T*T) := by
    rw [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul]
    rfl
  rw [gram,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,g,map_div₀,map_inv₀,Complex.conj_natCast,star_one,
    one_mul,← smul_sum,sum_const,card_univ,Fintype.card_fin]
  rw [← gram,h]
  have ne : (b:ℂ) ≠ 0 := by exact_mod_cast hb
  have e : ((d:ℂ)/b*(d/b))*N + (b:ℂ)⁻¹*(b:ℂ)⁻¹*m = 1 := by
    have he : (d:ℂ)^2*N+m=(b:ℂ)^2 := by exact_mod_cast eq
    field_simp
    linear_combination he
  have cast : (N:End ℂ (Space ι)) = (N:ℂ) • (1:End ℂ (Space ι)) := by
    rw [Nat.cast_smul_eq_nsmul,nsmul_one]
  rw [cast,← Nat.cast_smul_eq_nsmul ℂ m,
    smul_smul,smul_smul,← add_smul,e,one_smul]

omit [Fintype I] in
theorem padded (p : ℕ) (hp : 2 ≤ p) (inv : (p:ℂ)⁻¹ ∈ R)
    (sub : ∀ x ∈ R, x ∈ K)
    (clear : ∀ a ∈ K, ∃ d : ℕ, 0 < d ∧ (d:ℂ)*a ∈ R)
    (h : ScaledReturn K c t) : IntegralReturn K c t R := by
  classical
  obtain ⟨L,fl,A,a,N,s,r,np,rp,mem,gr,ev,eq⟩ := h
  letI := fl
  obtain ⟨d,dp,ok⟩ := clear_all K R
    (fun j : L × ι × ι => A j.1 (EuclideanSpace.basisFun ι ℂ j.2.2) j.2.1)
    (fun j => mem _ _ (basic K j.2.2) _) clear
  let k := d^2*N
  let b := p^k
  have large : k < b := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp k)
  have bp : 0 < b := lt_of_le_of_lt (Nat.zero_le _) large
  let m := b^2-k
  have me : d^2*N + m = b^2 := Nat.add_sub_of_le (large.le.trans (Nat.le_self_pow (by decide) _))
  have rb : (b:ℂ)⁻¹ ∈ R := by rw [show b=p^k from rfl,Nat.cast_pow,← inv_pow]; exact R.pow_mem inv _
  let α := (d:ℂ)/(b:ℂ)
  let B : L ⊕ Fin m → End ℂ (Space ι) := Sum.elim
    (fun j => α • A j) (fun _ => (b:ℂ)⁻¹ • (1:End ℂ (Space ι)))
  have nz : α ≠ 0 := div_ne_zero (by exact_mod_cast dp.ne') (by exact_mod_cast bp.ne')
  refine ⟨L ⊕ Fin m,inferInstance,B,Sum.elim (fun j => α*a j) (fun _ => (b:ℂ)⁻¹),
    ⟨fun i => Sum.inl (s i),Sum.inl_injective.comp s.injective⟩,α*r,
    mul_ne_zero nz rp,?_,?_,pad_gram A N d m b gr bp.ne' me,?_,?_⟩
  · rintro (j|j) x hx i
    · exact K.mul_mem (K.div_mem (by simp) (by simp)) (mem j x hx i)
    · exact K.mul_mem (sub _ rb) (hx i)
  · rintro (j|j) i l
    · change (d:ℂ)/b * A j (EuclideanSpace.basisFun ι ℂ l) i ∈ R
      rw [div_eq_mul_inv,mul_comm (d:ℂ),mul_assoc]
      exact R.mul_mem rb (ok (j,i,l))
    · change (b:ℂ)⁻¹ * (EuclideanSpace.basisFun ι ℂ l) i ∈ R
      apply R.mul_mem rb
      rw [EuclideanSpace.basisFun_apply]
      by_cases h : i=l
      · subst i; simp
      · simp [h]
  · rintro (j|j)
    · change α • (A j (vector c)) = (α * a j) • vector c
      rw [ev,smul_smul]
    · rfl
  · intro i
    change α*a (s i) = _
    rw [eq,mul_assoc]


theorem ring_return [FiniteDimensional ℚ K] (cc : ∀ a ∈ K, conj a ∈ K)
    (p : ℕ) (hp : 2 ≤ p) (inv : (p:ℂ)⁻¹ ∈ R)
    (sub : ∀ x ∈ R, x ∈ K)
    (clear : ∀ a ∈ K, ∃ d : ℕ, 0 < d ∧ (d:ℂ)*a ∈ R)
    (hc : c ≠ 0) (pivot : I) (ht : t pivot=1) :
    IntegralReturn K c t R ↔ NormalTest K c t := by
  rw [← fixed_full K c t hc cc pivot ht]
  constructor
  · rintro ⟨L,fl,A,a,s,r,rp,mem,_,gr,ev,eq⟩
    exact ⟨L,fl,A,a,1,s,r,Nat.one_pos,rp,mem,by simpa using gr,ev,eq⟩
  · exact padded K c t R p hp inv sub clear

end
end AllOutcomes
#print axioms AllOutcomes.ring_return
