import SynthRamified
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}

/-- The integral basis used at both small primes. -/
def lattice (p : ℕ) [Fact p.Prime] (a b : ℤ) : ℂ := a+b*root p
def qNorm (p : ℕ) (a b : ℤ) : ℤ := a^2+b^2-(p-2:ℤ)*a*b

theorem lattice_mem (p : ℕ) [Fact p.Prime] (a b : ℤ) : lattice p a b∈whole p :=
  (whole p).add_mem (by simp) ((whole p).mul_mem (by simp) (root_whole p))

theorem basis_pair (h : SmallPrime p) (g : z∈whole p) : ∃ a b : ℤ,z=lattice p a b := by
  induction g using Subring.closure_induction with
  | mem _ e =>
    rw [Set.mem_singleton_iff] at e;exact ⟨0,1,by simp [e,lattice]⟩
  | zero => exact ⟨0,0,by simp [lattice]⟩
  | one => exact ⟨1,0,by simp [lattice]⟩
  | add _ _ _ _ u v =>
    obtain ⟨a,b,rfl⟩ := u;obtain ⟨c,d,rfl⟩ := v
    exact ⟨a+c,b+d,by unfold lattice;push_cast;ring⟩
  | neg _ _ u =>
    obtain ⟨a,b,rfl⟩ := u;exact ⟨-a,-b,by unfold lattice;push_cast;ring⟩
  | mul _ _ _ _ u v =>
    obtain ⟨a,b,rfl⟩ := u;obtain ⟨c,d,rfl⟩ := v
    refine ⟨a*c-b*d,a*d+b*c-(p-2:ℤ)*b*d,?_⟩
    unfold lattice;push_cast
    linear_combination (b:ℂ)*d*root_quad h

theorem lattice_norm (h : SmallPrime p) (a b : ℤ) :
    conj (lattice p a b)*lattice p a b=(qNorm p a b:ℂ) := by
  simp only [lattice,qNorm,map_add,map_mul,map_intCast];push_cast
  linear_combination (a:ℂ)*b*root_trace h + (b:ℂ)^2*root_pair p

theorem whole_trace (h : SmallPrime p) (e : z∈whole p) :
    ∃ a : ℤ,z+conj z=(a:ℂ) := by
  obtain ⟨a,b,rfl⟩ := basis_pair h e
  refine ⟨2*a+(2-p:ℤ)*b,?_⟩
  simp only [lattice,map_add,map_mul,map_intCast];push_cast
  linear_combination (b:ℂ)*root_trace h

theorem whole_norm (h : SmallPrime p) (e : z∈whole p) :
    ∃ a : ℕ,conj z*z=(a:ℂ) := by
  obtain ⟨a,b,rfl⟩ := basis_pair h e
  rw [lattice_norm h]
  have w : 0≤qNorm p a b := by
    have d : ‖lattice p a b‖^2=(qNorm p a b:ℝ) := by
      apply Complex.ofReal_injective
      rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self,lattice_norm h,Complex.ofReal_intCast]
    exact_mod_cast d ▸ sq_nonneg ‖lattice p a b‖
  exact ⟨_,by rw [← Int.toNat_of_nonneg w, Int.cast_natCast]⟩

omit [Fact p.Prime] in
theorem Signed.neg (h : Signed p z) : Signed p (-z) := by
  rcases h with e|e
  · exact Or.inr (by rw [neg_neg,e])
  exact Or.inl e

theorem signed_root (p : ℕ) [Fact p.Prime] (n : ℕ) : Signed p (root p^n) :=
  Or.inl (by rw [← pow_mul,mul_comm,pow_mul,(primitive p).pow_eq_one,one_pow])

theorem signed_zeta (p : ℕ) [Fact p.Prime] : Signed p (root p) :=
  Or.inl (primitive p).pow_eq_one

theorem signed_third : Signed 3 (1+root 3) := by
  rw [show 1+root 3= -(root 3^2) by linear_combination ternary_relation]
  exact (signed_root 3 2).neg

theorem signed_lattice (h : SmallPrime p) {a b : ℤ}
    (e : qNorm p a b=1) : Signed p (lattice p a b) := by
  have u : a^2≤2 ∧ b^2≤2 := by
    rcases h with rfl|rfl <;> norm_num [qNorm] at e <;> constructor <;>
      nlinarith [sq_nonneg (2*a-b),sq_nonneg (2*b-a)]
  have v : -1≤a ∧ a≤1 ∧ -1≤b ∧ b≤1 := by
    obtain ⟨m,n⟩ := u
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith
  obtain ⟨l,r,t,w⟩ := v
  rcases h with rfl|rfl <;> interval_cases a <;> interval_cases b <;>
    norm_num [qNorm] at e
  all_goals norm_num [lattice]
  all_goals first
    | exact Signed.one _
    | exact (Signed.one _).neg
    | exact signed_zeta _
    | exact (signed_zeta _).neg
    | exact signed_third
    | convert signed_third.neg using 1;ring

theorem signed_of_norm (h : SmallPrime p) (g : z∈whole p) (e : conj z*z=1) :
    Signed p z := by
  obtain ⟨a,b,rfl⟩ := basis_pair h g
  rw [lattice_norm h] at e
  exact signed_lattice h (by exact_mod_cast e)

end
end Synthesis
#print axioms Synthesis.whole_norm
#print axioms Synthesis.signed_of_norm
