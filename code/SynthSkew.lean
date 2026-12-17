import SynthField
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}

def skew (p : ℕ) [Fact p.Prime] := root p-conj (root p)

theorem squared_root (p : ℕ) [Fact p.Prime] :
    root p^2≠1 ∧ (root p^2)^p=1 := by
  have t : 2<period p := by
    have b := (Fact.out:p.Prime).two_le
    unfold period;split <;> omega
  refine ⟨fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) t)
    ((primitive p).dvd_of_pow_eq_one 2 h),?_⟩
  by_cases b : p=2
  · subst p;rw [← pow_mul];exact (primitive 2).pow_eq_one
  have g : root p^p=1 := by simpa [period,b] using (primitive p).pow_eq_one
  rw [← pow_mul,mul_comm,pow_mul,g,one_pow]

theorem skew_unit (p : ℕ) [Fact p.Prime] :
    ∃ u∈ringP p,skew p*u=1 := by
  let w := root p^2
  have m : w∈ringP p := (ringP p).pow_mem (root_R p) _
  let v := ∑ i∈range p,∑ j∈range i,w^j
  have e : (w-1)*v= -(p:ℂ) := by
    unfold v
    rw [Finset.mul_sum]
    simp_rw [mul_geom_sum]
    rw [sum_sub_distrib,geom_sum_eq (squared_root p).1,(squared_root p).2]
    simp
  have u : skew p*root p=w-1 := by
    unfold skew w
    rw [sub_mul,← pow_two,root_dagger,inv_mul_cancel₀ ((primitive p).ne_zero
      (by have := period_gt p;omega))]
  have b : v∈ringP p := (ringP p).sum_mem (fun _ _ => (ringP p).sum_mem
    (fun _ _ => (ringP p).pow_mem m _))
  refine ⟨root p*(v*(-(p:ℂ)⁻¹)),(ringP p).mul_mem (root_R p)
    ((ringP p).mul_mem b ((ringP p).neg_mem (inverse_R p))),?_⟩
  rw [← mul_assoc,u,← mul_assoc,e,neg_mul_neg,mul_inv_cancel₀
    (by exact_mod_cast (Fact.out:p.Prime).ne_zero)]

theorem skew_ne (p : ℕ) [Fact p.Prime] : skew p≠0 := by
  obtain ⟨u,_,e⟩ := skew_unit p
  exact fun b => zero_ne_one (by simpa only [b,zero_mul] using e)

theorem skew_inv (p : ℕ) [Fact p.Prime] : (skew p)⁻¹∈ringP p := by
  obtain ⟨u,m,e⟩ := skew_unit p
  rwa [inv_eq_of_mul_eq_one_right e]

theorem skew_bar (p : ℕ) [Fact p.Prime] : conj (skew p)= -skew p := by
  rw [skew,map_sub,starRingEnd_self_apply,neg_sub]

theorem trace_one (p : ℕ) [Fact p.Prime] : ∃ u∈ringP p,u+conj u=1 := by
  refine ⟨root p*(skew p)⁻¹,(ringP p).mul_mem (root_R p) (skew_inv p),?_⟩
  rw [map_mul,map_inv₀,skew_bar,inv_neg,mul_neg,← sub_eq_add_neg,← sub_mul]
  exact mul_inv_cancel₀ (skew_ne p)

end
end Synthesis
#print axioms Synthesis.skew_unit
#print axioms Synthesis.trace_one
