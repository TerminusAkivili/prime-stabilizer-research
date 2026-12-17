import SynthContinue
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
namespace Qubit

open Fidelity (mass_scale mass_zero)
variable {q u : ℝ}

theorem Retry.mul (e : Retry q) (d : Retry u) : Retry (q*u) := by
  obtain ⟨_,I,i,F,P,h,g,m⟩ := e
  obtain ⟨J,j,Q,H⟩ := d.continue_on_failure
  choose G k w b using H
  have r := (h.raw.adapt (M:=fun _ => J) (G:=fun i => G (P i)) (fun i => k _)).rename
    (Equiv.sigmaEquivProd I J).symm
  obtain ⟨n,v⟩ := r.allot
  refine ⟨n,I×J,inferInstance,_,fun x => P x.1 ∨ Q x.2,v,?_,?_⟩
  · rintro ⟨i,j⟩
    obtain ⟨z,e⟩ := g i
    obtain ⟨a,f⟩ := w (P i) j
    refine ⟨z*a,?_⟩
    change G (P i) () j (F () i borrowed)=_
    rw [e,map_smul,f,smul_smul]
  rw [Fintype.sum_prod_type,mul_comm q,mul_assoc,← m,mul_sum]
  apply sum_congr rfl
  intro i _
  obtain ⟨z,a⟩ := g i
  refine Eq.trans (b:=(∑ j,if P i ∨ Q j then 0 else mass (G (P i) () j (F () i borrowed)))) ?_ ?_
  · apply sum_congr rfl
    intro j _
    congr 1
  have e : (∑ j,if P i ∨ Q j then 0 else mass (G (P i) () j (F () i borrowed)))=
      ‖z‖^2*(∑ j,if P i ∨ Q j then 0 else mass (G (P i) () j (branch (P i)))) := by
    rw [mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    split
    · rw [mul_zero]
    rw [a,map_smul,mass_scale]
  rw [e,b,a,mass_scale]
  split <;> ring

theorem repeated (n : ℕ) : Retry ((1/4)^n) := by
  induction n with
  | zero => rw [pow_zero];exact retry_zero
  | succ n h => rw [pow_succ];exact h.mul retry_once

theorem arbitrarily_reliable {ε : ℝ} (e : 0<ε) : ∃ q : ℝ,q<ε ∧ Retry q := by
  obtain ⟨n,u⟩ := exists_pow_lt_of_lt_one e (by norm_num : (1:ℝ)/4<1)
  exact ⟨_,u,repeated n⟩

theorem Retry.protocol (e : Retry q) (v : q<1) :
    Protocol (cubes 2) borrowed target true := by
  obtain ⟨n,I,i,F,P,h,g,m⟩ := e
  refine ⟨n,I,i,F,univ.filter P,h,fun _ _ i => ?_,fun _ => ⟨?_,?_⟩⟩
  · obtain ⟨z,w⟩ := g i
    exact ⟨_,w.trans (left_pair z (if P i then target else point 0) borrowed)⟩
  · intro i k
    obtain ⟨z,w⟩ := g i
    exact ⟨z,by rw [branch,if_pos (mem_filter.mp k).2] at w;exact w⟩
  by_contra! k
  have w := (h.raw.net.balanced ()).total borrowed
  have a : q*mass borrowed=mass borrowed := by
    rw [← m];apply Eq.trans _ w
    exact sum_congr rfl fun i _ => by
      split
      · next u => exact ((mass_zero _).mpr (k i (mem_filter.mpr ⟨mem_univ _,u⟩))).symm
      rfl
  exact (mul_lt_of_lt_one_left borrowed_pos v).ne a

theorem complete_return : Protocol (cubes 2) borrowed target true :=
  retry_once.protocol (by norm_num)

end Qubit

end
end Synthesis
#print axioms Synthesis.Qubit.repeated
#print axioms Synthesis.Qubit.arbitrarily_reliable
#print axioms Synthesis.Qubit.complete_return
