import SynthTrial
import AbelOne
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
namespace Qubit

open Fidelity (mass_scale mass_zero)
def branch (P : Prop) := pair (if P then target else point (0:Bit)) borrowed

/-- A complete physical trial with relative failure probability q and a
fixed output on failure. Records include all the synthesis corrections. -/
def Retry (q : ℝ) :=
  ∃ (n : ℕ) (I : Type) (_ : Fintype I) (F : (cubes 2).Θ → I → Op Bit (Bit×Bit))
    (P : I → Prop),Allot (cubes 2) n F ∧
    (∀ i,∃ z : ℂ,F () i borrowed=z • branch (P i)) ∧
    (∑ i,if P i then 0 else mass (F () i borrowed))=q*mass borrowed

theorem borrowed_pos : 0<mass borrowed := mass_pos (nz_vec (1+r))

theorem retry_once : Retry (1/4) := by
  obtain ⟨I,i,F,h,k⟩ := trial_gate
  obtain ⟨n,g⟩ := (raw_cubes (h.seq (.free .read))).allot
  let P (i : I×Bit) := i.2=0
  refine ⟨n,I×Bit,inferInstance,_,P,g,fun x => ?_,?_⟩
  · obtain ⟨z,e⟩ := k () x.1
    refine ⟨z*(2:ℂ)⁻¹,?_⟩
    simp only [LinearMap.comp_apply,e,LinearMap.smul_apply,map_smul,mul_smul]
    rcases split x.2 with a|a
    · simp [-linear_apply,branch,P,a,trial_success]
    simp [-linear_apply,branch,P,a,trial_failure]
  rw [Fintype.sum_prod_type,← (h.balanced ()).total borrowed,mul_sum]
  apply sum_congr rfl
  intro j _
  obtain ⟨z,e⟩ := k () j
  have m := ((gram_iff _).mp trial_gram).mass borrowed
  simp only [sum_two,P,LinearMap.comp_apply,e,LinearMap.smul_apply,map_smul]
  simp only [if_true,one_ne_zero,if_false,zero_add,mass_scale,trial_probability.2,m]
  ring

set_option maxHeartbeats 450000 in
theorem retry_zero : Retry 1 := by
  have g : Raw (cubes 2) (fun _ (_ : Unit) => attach (X:=Bit) (point (0:Bit))) :=
    .free (.prep _ (ray_point _) (mass_point _) (field_site _))
  obtain ⟨n,v⟩ := (g.after (Direct.wire _ (AddEquiv.prodComm : Bit×Bit ≃+ Bit×Bit))).allot
  refine ⟨n,Unit,inferInstance,_,fun _ => False,v,fun _ => ⟨1,?_⟩,?_⟩
  · rw [one_smul,branch,if_neg id];exact wire_swap borrowed (point (0:Bit))
  rw [Fintype.sum_unique,if_neg id]
  change mass (push (AddEquiv.prodComm : Bit×Bit ≃+ Bit×Bit) (pair borrowed (point (0:Bit))))=_
  rw [wire_swap,tensor_mass,mass_point]

end Qubit

end
end Synthesis
#print axioms Synthesis.Qubit.retry_once
#print axioms Synthesis.Qubit.retry_zero
