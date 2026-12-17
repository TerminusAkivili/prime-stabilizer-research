import AbelJoint
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Fidelity (joint power mass_power)

theorem Clifford.coeff_mod (T : Clifford X Y) (f : X → ℂ) (u : Label X) :
    energy (T.map f) (T.lab u) = energy f u := by
  obtain ⟨a,_,e⟩ := T.act u
  have k : ‖a‖^2=1 := by
    have hn := mass_pos (ray_point (0:X)).1
    have t := shift_mass (T.lab u) (T.map (point 0))
    rw [e,mass_scale,T.mass_eq,T.mass_eq,shift_mass] at t
    exact mul_right_cancel₀ hn.ne' (t.trans (one_mul _).symm)
  rw [energy,coeff,e,bracket_scale,T.gram,norm_mul,mul_pow,k,one_mul]
  rfl

theorem Clifford.metric (T : Clifford X Y) (f : X → ℂ) : alpha (T.map f) = alpha f := by
  rw [alpha,alpha,T.size]
  congr 1
  symm
  exact Fintype.sum_equiv T.lab.toEquiv _ _ fun u => congrArg (fun a => a^2) (T.coeff_mod f u).symm

theorem alpha_rename (e : Y ≃+ X) (f : X → ℂ) :
    alpha (fun y => f (e y))=alpha f := (Clifford.rename e.symm).metric f

theorem alpha_copies (n : ℕ) (f : X → ℂ) : alpha (copies n f)=alpha f ^ n := by
  induction n with
  | zero =>
    have t : Ray (copies 0 f) := by
      simpa [copies] using ray_char (0:Dual (Fin 0 → X))
    rw [pow_zero]
    exact (pure_gap (by rw [mass_copies,pow_zero] : mass (copies 0 f)=1)).mpr t
  | succ n ih =>
    let E : (Fin (n+1) → X) ≃+ X × (Fin n → X) :=
      { (Fin.consEquiv (fun _ : Fin (n+1) => X)).symm with
        map_add' := fun _ _ => rfl }
    have e : copies (n+1) f=fun x => pair f (copies n f) (E x) := by
      funext x;rw [copies,Fin.prod_univ_succ];rfl
    rw [e,alpha_rename,alpha_pair,ih,pow_succ']

end
end AbelPauli
#print axioms AbelPauli.alpha_copies
