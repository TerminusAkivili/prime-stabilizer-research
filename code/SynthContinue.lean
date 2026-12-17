import SynthRetries
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
namespace Qubit

open Fidelity (mass_scale mass_zero)
variable {q : ℝ}

/-- If success was already obtained the target is untouched. Otherwise
read the fixed zero output and start the next attempt on the catalyst. -/
theorem Retry.continue_on_failure (e : Retry q) :
    ∃ (I : Type) (_ : Fintype I) (Q : I → Prop),∀ P : Prop,
      ∃ F : (cubes 2).Θ → I → Op (Bit×Bit) (Bit×Bit),Raw (cubes 2) F ∧
        (∀ i,∃ z : ℂ,F () i (branch P)=z • branch (P ∨ Q i)) ∧
        (∑ i,if P ∨ Q i then 0 else mass (F () i (branch P)))=
          if P then 0 else q*mass (branch P) := by
  obtain ⟨_,J,j,G,Q,h,k,w⟩ := e
  obtain ⟨j₀,_⟩ := h.raw.net.exists_record () (f:=borrowed) (nz_vec (1+r))
  refine ⟨Bit×J,inferInstance,fun i => Q i.2,fun P => ?_⟩
  by_cases b : P
  · have t : Raw (cubes 2) (fun _ i => point ((0:Bit),j₀) i •
        (LinearMap.id : Op (Bit×Bit) (Bit×Bit))) := .free (.coin _ (mass_point _))
    refine ⟨_,t,fun i => ⟨point ((0:Bit),j₀) i,?_⟩,by simp [b]⟩
    simp [branch,b]
  have a := (Raw.free (s:=cubes 2) (Schedule.read (X:=Bit) (Y:=Bit))).seq h.raw
  have c (x : Bit) : rows x (branch P)=point (0:Bit) x • borrowed := by
    rw [branch,if_neg b];rfl
  refine ⟨_,a,?_,?_⟩
  · rintro ⟨x,i⟩
    obtain ⟨z,v⟩ := k i
    exact ⟨point (0:Bit) x*z,by simp only [LinearMap.comp_apply,c,map_smul,v,smul_smul,or_iff_right b]⟩
  rw [Fintype.sum_prod_type,sum_two,if_neg b]
  simp only [LinearMap.comp_apply,c,map_zero,or_iff_right b,point,one_ne_zero,if_true,if_false,
    one_smul,zero_smul,(mass_zero (0:Bit×Bit → ℂ)).mpr rfl,ite_self,sum_const_zero,add_zero,w]
  simp only [branch,if_neg b,tensor_mass,mass_point,one_mul]

end Qubit

end
end Synthesis
#print axioms Synthesis.Qubit.Retry.continue_on_failure
