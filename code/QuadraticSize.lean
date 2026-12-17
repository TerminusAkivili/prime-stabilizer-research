import QuadraticLower
import SynthRay
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
namespace Qubit
open Weyl (Register)
open Complex
variable {d l : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

def length (d : ℕ) := if d%8=7 then 2 else 1
def ray (d : ℕ) := vec (surd d)
def state (d : ℕ) := Weyl.normalize (ray d)
def Herald (d n : ℕ) := ∃ c : Register 2 n → ℂ,mass c=1 ∧ Protocol (cubes 2) c (ray d) true
def Sure (d n : ℕ) := ∃ c : Register 2 n → ℂ,mass c=1 ∧ Prepares 2 c (state d)

theorem state_unit (d : ℕ) : mass (state d)=1 := Weyl.unit (nz_vec _)

theorem ray_mass (d : ℕ) : mass (ray d)=(d:ℝ)+1 := by
  have a : ‖surd d‖^2=(d:ℝ) := by
    rw [surd,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]
  rw [mass,sum_two,ray,vec_zero,vec_one,norm_one,one_pow,a,add_comm]

theorem corner (d : ℕ) :
    Deterministic.density (state d) (0,0)=((d+1:ℕ):ℂ)⁻¹ := by
  have k : Weyl.amplitude (ray d)=surd (d+1) := by
    rw [Weyl.amplitude,ray_mass,surd,Nat.cast_add,Nat.cast_one]
  have r : state d 0=(surd (d+1))⁻¹ := by
    rw [state,Weyl.normalize,k,Pi.smul_apply,smul_eq_mul,ray,vec_zero,mul_one]
  change state d 0*conj (state d 0)=_
  rw [r,map_inv₀,surd_conj,← sq,inv_pow,surd_sq]

theorem Herald.minimum (h : Herald d n) (u : 1<d) (v : Squarefree d) : length d≤n := by
  obtain ⟨c,g,r⟩ := h
  have w : Witness (K 2) c (surd d) :=
    (normal_iff (fun _ => K_star)).mp
      ((cubic_field 2).normal_necessary (reg 2 n) (unit_ne g) (vec_zero _) r) 1
  cases n with
  | zero => exact (outside u v (zero_qubits (unit_ne g) w)).elim
  | succ n =>
    cases n with
    | zero =>
      have k : d%8≠7 := fun t => one_impossible (by rw [reg_size,pow_one]) u v t (unit_ne g) w
      simp [length,k]
    | succ n => unfold length;split <;> omega

theorem Sure.herald (h : Sure d n) : Herald d n := by
  obtain ⟨c,g,r⟩ := h
  have b := ((prepares_iff g (state_unit d)).mp r).rescale _ (Weyl.amp_ne
    (show ray d≠0 from nz_vec _))
  rw [state,Weyl.restore] at b
  exact ⟨c,g,(protocol_iff () (field_site 2)).mpr (b.produce (unit_ne g))⟩

theorem Sure.power (h : Sure d n) : ∃ l : ℕ,d+1=2^l := by
  obtain ⟨c,g,r⟩ := h
  exact ((prepares_iff g (state_unit d)).mp r).denominator (reg 2 n)
    (unit_ne g) (state_unit d) (Nat.succ_pos d) (0,0) (corner d)

end Qubit

end
end Synthesis
#print axioms Synthesis.Qubit.Herald.minimum
#print axioms Synthesis.Qubit.Sure.herald
#print axioms Synthesis.Qubit.Sure.power
