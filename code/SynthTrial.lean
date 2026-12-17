import SynthRadical
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
namespace Qubit

open Matrix
open Fidelity (mass_scale mass_zero)
open Weyl (bracket_self)

/-- Flag zero carries I and J. Flag one carries I and a zero block. -/
def trial : Matrix (Bit×Bit×Bit) Bit ℂ := Matrix.of fun y i =>
  (2:ℂ)⁻¹ * (if y.2.1=0 then point i y.2.2 else
    if y.1=0 then (if y.2.2=0 ∧ i=0 then -1 else 1) else 0)

theorem trial_gram : trialᴴ*trial=1 := by
  ext i j
  rw [Matrix.mul_apply]
  rcases split i with rfl|rfl <;> rcases split j with rfl|rfl <;>
    simp [Fintype.sum_prod_type,sum_two,Matrix.conjTranspose_apply,trial,
      point,map_ofNat] <;> norm_num

theorem trial_ring : InRing 2 trial := by
  intro y i
  have v : (2:ℂ)⁻¹∈ringP 2 := by simpa using inverse_R 2
  apply (ringP 2).mul_mem v
  unfold point
  split_ifs <;> simp

theorem trial_gate : Gate (cubes 2) (linear trial) :=
  unconditional_two (cubes 2) (field_site 2) (both (field_site 2) (both (field_site 2) (field_site 2)))
    trial_ring trial_gram

theorem trial_success :
    rows 0 (linear trial borrowed)=(2:ℂ)⁻¹ • pair target borrowed := by
  funext ⟨i,j⟩
  change (∑ k,trial (0,i,j) k*borrowed k)=_
  rcases split i with rfl|rfl <;> rcases split j with rfl|rfl <;>
    simp [sum_two,trial,point,target,borrowed,pair] <;> ring_nf
  simp [add_comm]

theorem trial_failure :
    rows 1 (linear trial borrowed)=(2:ℂ)⁻¹ • pair (point (0:Bit)) borrowed := by
  funext ⟨i,j⟩
  change (∑ k,trial (1,i,j) k*borrowed k)=_
  rcases split i with rfl|rfl <;> rcases split j with rfl|rfl <;>
    simp [trial,point,borrowed,pair]

theorem tensor_mass {X Y : Type} [Fintype X] [Fintype Y] (f : X → ℂ) (g : Y → ℂ) :
    mass (pair f g)=mass f*mass g :=
  Complex.ofReal_injective (by
    rw [Complex.ofReal_mul,← bracket_self,← bracket_self,← bracket_self,bracket_pair])

theorem target_mass : mass target=3 := by
  have r2 : ‖r‖^2=2 := by
    rw [← norm_pow,r_sq,Complex.norm_ofNat]
  simp [mass,sum_two,target,r2];norm_num

theorem trial_probability :
    mass (rows 0 (linear trial borrowed))=3/4*mass borrowed ∧
    mass (rows 1 (linear trial borrowed))=1/4*mass borrowed := by
  rw [trial_success,trial_failure,mass_scale,mass_scale,tensor_mass,tensor_mass,
    target_mass,mass_point,norm_inv,Complex.norm_ofNat]
  constructor <;> ring

end Qubit

end
end Synthesis
#print axioms Synthesis.Qubit.trial_gate
#print axioms Synthesis.Qubit.trial_success
#print axioms Synthesis.Qubit.trial_failure
#print axioms Synthesis.Qubit.trial_probability
