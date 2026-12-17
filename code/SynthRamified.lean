import SynthSigns
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}

open AbelPauli (point)
def piFac (p : ℕ) [Fact p.Prime] := 1-root p

theorem root_whole (p : ℕ) [Fact p.Prime] : root p∈whole p :=
  Subring.subset_closure (Set.mem_singleton _)

theorem whole_sub : whole p≤ringP p :=
  Subring.closure_le.mpr (Set.singleton_subset_iff.mpr (root_R p))

theorem whole_root (h : z^period p=1) : z∈whole p := by
  obtain ⟨i,_,rfl⟩ := root_order h
  exact (whole p).pow_mem (root_whole p) _

theorem whole_of_p (h : z^p=1) : z∈whole p := by
  obtain ⟨i,e⟩ := period_dvd p
  apply whole_root;rw [e,pow_mul,h,one_pow]

theorem root_bar (p : ℕ) [Fact p.Prime] : conj (root p)∈whole p := by
  apply whole_root;rw [← map_pow,(primitive p).pow_eq_one,map_one]

theorem root_pair (p : ℕ) [Fact p.Prime] : conj (root p)*root p=1 := by
  rw [root_dagger,inv_mul_cancel₀ (root_ne p)]

theorem root_trace (h : SmallPrime p) :
    root p+conj (root p)=2-(p:ℂ) := by
  rcases h with rfl|rfl
  · simp [root_I]
  rw [ternary_star];push_cast;linear_combination ternary_relation

theorem root_quad (h : SmallPrime p) :
    root p^2+((p:ℂ)-2)*root p+1=0 := by
  linear_combination root p * root_trace h - root_pair p

theorem pi_mem (p : ℕ) [Fact p.Prime] : piFac p∈whole p :=
  (whole p).sub_mem (whole p).one_mem (root_whole p)

theorem pi_ne (p : ℕ) [Fact p.Prime] : piFac p≠0 :=
  sub_ne_zero.mpr ((primitive p).ne_one (period_gt p)).symm

theorem pi_mass (h : SmallPrime p) : conj (piFac p)*piFac p=(p:ℂ) := by
  rw [piFac,map_sub,map_one]
  linear_combination root_pair p - root_trace h

theorem pi_sq (h : SmallPrime p) : piFac p ^ 2= -root p * (p:ℂ) := by
  rw [piFac]
  linear_combination root_quad h

theorem pi_flip (p : ℕ) [Fact p.Prime] :
    conj (piFac p) = piFac p * (-conj (root p)) := by
  rw [piFac,map_sub,map_one]
  linear_combination -root_pair p

theorem beta_pi (h : SmallPrime p) : beta p*piFac p∈whole p := by
  rcases h with rfl|rfl
  · have g : beta 2*piFac 2=1 := by
      rw [beta,if_pos rfl,piFac,root_I];linear_combination -(1/2:ℂ)*Complex.I_sq
    rw [g];simp
  have g : beta 3*piFac 3=1+root 3 := by
    rw [beta,if_neg (by decide : 3≠2),piFac]
    linear_combination -(2/3:ℂ)*ternary_relation
  rw [g];exact (whole 3).add_mem (whole 3).one_mem (root_whole 3)

theorem beta_mem (h : SmallPrime p) : beta p∈ringP p := by
  have t := (ringP p).mul_mem ((ringP p).mul_mem (whole_sub (beta_pi h))
    (ring_star (whole_sub (pi_mem p)))) (inverse_R p)
  rwa [mul_assoc (beta p),mul_comm (piFac p),pi_mass h,mul_assoc,mul_inv_cancel₀
    (by exact_mod_cast (Fact.out:p.Prime).ne_zero),mul_one] at t

theorem butterfly_entries (h : SmallPrime p) :
    InRing p (array (butterfly p)) := by
  intro i j
  change butterfly p (point j) i∈_
  rw [b_entry h]
  exact (ringP p).mul_mem (beta_mem h) (in_ring_p (char_root (field_site p) _ _))

end
end Synthesis
#print axioms Synthesis.pi_mass
#print axioms Synthesis.beta_pi
#print axioms Synthesis.butterfly_entries
