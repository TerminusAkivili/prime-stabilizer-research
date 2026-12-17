import SynthFrame
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}

open Weyl (Register)
variable {I : Type} [Fintype I] {v : I → ℂ}

def PhaseSum (p : ℕ) (z : ℂ) :=
  ∃ (I : Type) (_ : Fintype I) (a : I → ℂ),(∀ i,a i^period p=1) ∧ ∑ i,a i=z

omit [Fact p.Prime] in
theorem PhaseSum.single (h : z^period p=1) : PhaseSum p z :=
  ⟨Unit,inferInstance,fun _ => z,fun _ => h,Fintype.sum_unique _⟩

omit [Fact p.Prime] in
theorem PhaseSum.add (h : PhaseSum p z) (k : PhaseSum p w) : PhaseSum p (z+w) := by
  obtain ⟨I,i,f,a,b⟩ := h;obtain ⟨J,j,g,c,d⟩ := k
  refine ⟨I ⊕ J,inferInstance,Sum.elim f g,?_,?_⟩
  · exact Sum.rec a c
  simp [Fintype.sum_sum_type,b,d]

omit [Fact p.Prime] in
theorem PhaseSum.mul (h : PhaseSum p z) (k : PhaseSum p w) : PhaseSum p (z*w) := by
  obtain ⟨I,i,f,a,b⟩ := h;obtain ⟨J,j,g,c,d⟩ := k
  exact ⟨I×J,inferInstance,fun x => f x.1*g x.2,fun _ => by rw [mul_pow,a,c,one_mul],
    by rw [← b,← d,Fintype.sum_prod_type,sum_mul_sum]⟩

theorem PhaseSum.minus (p : ℕ) [Fact p.Prime] : PhaseSum p (-1) := by
  let v := (range (period p)).erase 0
  refine ⟨↥v,inferInstance,fun i => root p^i.val,fun i => ?_,?_⟩
  · rw [← pow_mul,mul_comm,pow_mul,(primitive p).pow_eq_one,one_pow]
  rw [← v.sum_subtype (p:=fun i => i∈v) (fun _ => Iff.rfl) (fun i => root p^i)]
  have e : 0∈range (period p) := mem_range.mpr (Nat.zero_lt_of_lt (period_gt p))
  rw [sum_erase_eq_sub e,(primitive p).geom_sum_eq_zero (period_gt p),pow_zero,zero_sub]

def whole (p : ℕ) [Fact p.Prime] := Subring.closure ({root p}:Set ℂ)

theorem integral_word (e : z∈whole p) : PhaseSum p z := by
  induction e using Subring.closure_induction with
  | mem x h =>
    rw [Set.mem_singleton_iff] at h
    rw [h];exact .single (primitive p).pow_eq_one
  | zero => exact ⟨Empty,inferInstance,Empty.elim,(by simp),by simp⟩
  | one => exact .single (one_pow _)
  | add _ _ _ _ u v => exact u.add v
  | neg _ _ u => simpa using (PhaseSum.minus p).mul u
  | mul _ _ _ _ u v => exact u.mul v

theorem common_denominator (g : root p∈R) (h : ∀ i,v i∈K p) :
    ∃ n : ℕ,0<n ∧ ∀ i,(n:ℂ)*v i∈R := by
  choose d t b using fun i => clear g (h i)
  refine ⟨∏ i,d i,prod_pos fun i _ => t i,fun i => ?_⟩
  rw [← mul_prod_erase _ d (mem_univ i),Nat.cast_mul,mul_comm (d i:ℂ),mul_assoc]
  have t (a : ℕ) : (a:ℂ)∈R := by simp
  exact R.mul_mem (t _) (b i)

theorem words (h : ∀ i,v i∈K p) :
    ∃ (d n : ℕ) (a : I → Register p n → ℂ),0<d ∧
      (∀ i j,a i j=0 ∨ a i j^period p=1) ∧ ∀ i,∑ j,a i j=(d:ℂ)*v i := by
  obtain ⟨d,nd,e⟩ := common_denominator (R:=whole p)
    (Subring.subset_closure (Set.mem_singleton _)) h
  choose M m g r q using fun i => integral_word (e i)
  letI := m
  obtain ⟨n,⟨b⟩⟩ := fit p (Σ i,M i)
  let a (i : I) (j : M i) := b ⟨i,j⟩
  have inj (i : I) : Function.Injective (a i) :=
    fun _ _ k => by simpa using b.injective k
  refine ⟨d,n,fun i => Function.extend (a i) (g i) 0,nd,fun i j => ?_,fun i => ?_⟩
  · by_cases z : ∃ t,a i t=j
    · obtain ⟨t,rfl⟩ := z;right;dsimp only;rw [(inj i).extend_apply,r]
    left;exact Function.extend_apply' _ _ j z
  exact (Fintype.sum_of_injective _ (inj i) (g i) _ (fun j k =>
    Function.extend_apply' _ _ j k) (fun t => ((inj i).extend_apply _ _ t).symm)).symm.trans (q i)

end
end Synthesis
#print axioms Synthesis.words
#print axioms Synthesis.integral_word
