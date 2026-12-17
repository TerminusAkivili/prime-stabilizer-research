import SynthResidue
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}

open RankTransfer
variable {X : Type} [Fintype X] {f : X → ℂ}

theorem larger_power (h : piFac p ^ n*z∈whole p) (e : n≤k) : piFac p^k*z∈whole p := by
  obtain ⟨r,b⟩ := Nat.exists_eq_add_of_le e
  rw [b,add_comm,pow_add,mul_assoc]
  exact (whole p).mul_mem ((whole p).pow_mem (pi_mem p) _) h

theorem has_power (h : SmallPrime p) (e : z∈ringP p) : ∃ n,piFac p ^ n*z∈whole p := by
  induction e using Subring.closure_induction with
  | mem x g =>
    rcases g with rfl|g
    · exact ⟨0,by simpa using root_whole p⟩
    rw [Set.mem_singleton_iff] at g
    refine ⟨2,?_⟩
    rw [g,pi_sq h,mul_assoc,mul_inv_cancel₀ (by exact_mod_cast (Fact.out:p.Prime).ne_zero),mul_one]
    exact (whole p).neg_mem (root_whole p)
  | zero => exact ⟨0,by simp⟩
  | one => exact ⟨0,by simp⟩
  | add _ _ _ _ x y =>
    obtain ⟨n,a⟩ := x;obtain ⟨m,b⟩ := y
    refine ⟨max n m,?_⟩
    rw [mul_add]
    exact (whole p).add_mem (larger_power a (le_max_left _ _)) (larger_power b (le_max_right _ _))
  | neg _ _ x =>
    obtain ⟨n,a⟩ := x;exact ⟨n,by rw [mul_neg];exact (whole p).neg_mem a⟩
  | mul _ _ _ _ x y =>
    obtain ⟨n,a⟩ := x;obtain ⟨m,b⟩ := y
    exact ⟨n+m,by rw [pow_add,mul_mul_mul_comm];exact (whole p).mul_mem a b⟩

theorem common_power (h : SmallPrime p) (g : ∀ i,f i∈ringP p) :
    ∃ n,∀ i,(piFac p^n • f) i∈whole p := by
  choose d t using fun i => has_power h (g i)
  exact ⟨univ.sup d,fun i => larger_power (t i) (le_sup (f:=d) (mem_univ i))⟩

def dirty (p : ℕ) [Fact p.Prime] (v : X → ℂ) :=
  univ.filter fun i => ¬Divisible p (v i)

theorem mem_dirty {i : X} : i∈dirty p f ↔ ¬Divisible p (f i) := by simp [dirty]

theorem dirty_count (h : SmallPrime p) (v : X → ℂ) (g : ∀ x,v x∈whole p)
    (e : bracket v v=(p:ℂ)^(n+1)) : p ∣ (dirty p v).card := by
  choose b k using fun x => norm_offset h (g x)
  have a (x) : conj (v x)*v x=(if x∈dirty p v then 1 else 0)+(p:ℂ)*b x := by
    rw [k];by_cases t : Divisible p (v x) <;> simp [mem_dirty,t]
  have u : ((dirty p v).card:ℂ)+p*((∑ x,b x:ℤ):ℂ)=(p:ℂ)^(n+1) := by
    rw [← e,bracket]
    simp only [a,sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,Int.cast_sum,nsmul_eq_mul,mul_one]
  have d : (p:ℤ) ∣ ((dirty p v).card:ℤ) := by
    refine ⟨(p:ℤ)^n-∑ x,b x,?_⟩
    have r : ((dirty p v).card:ℂ)=p*((p:ℂ)^n-↑(∑ x,b x:ℤ)) := by
      rw [pow_succ] at u;linear_combination u
    exact_mod_cast r
  exact_mod_cast d

theorem numerator_gram (h : SmallPrime p) (e : mass f=1) (n : ℕ) :
    bracket (piFac p^n • f) (piFac p^n • f)=(p:ℂ)^n := by
  rw [Weyl.bracket_scale_left,Weyl.bracket_scale,Weyl.bracket_self,e,Complex.ofReal_one,
    mul_one,map_pow,← mul_pow,pi_mass h]

end
end Synthesis
#print axioms Synthesis.common_power
#print axioms Synthesis.dirty_count
