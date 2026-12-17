import AbelWinning
import AbelPowerMetric
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
variable {A : Op X Y} {B : Op Y Z} {u a : Label X} {v b : Label Y} {w : Label Z}

def visibility (f : X → ℂ) (u : Label X) := energy f u / mass f^2

theorem visibility_neg (f : X → ℂ) (u : Label X) :
    visibility f (-u) = visibility f u := by
  have e := shift_bracket u f (shift (-u) f)
  rw [compose,add_neg_cancel,shift_zero,bracket_scale,← bracket_symm f (shift u f)] at e
  have q := congrArg (fun z : ℂ => ‖z‖) e.symm
  simp only [norm_mul,AddChar.norm_apply,one_mul,RCLike.norm_conj] at q
  rw [visibility,visibility,energy,energy,coeff,coeff,q]

theorem visibility_scale (f : X → ℂ) {c : ℂ} (nc : c≠0) (u : Label X) :
    visibility (c • f) u=visibility f u := by
  rw [visibility,energy,coeff,shift_scale,bracket_scale_left,bracket_scale,mass_scale,
    norm_mul,norm_mul,RCLike.norm_conj,mul_pow,mul_pow,mul_pow,← mul_assoc,← sq,
    mul_div_mul_left _ _ (by exact pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.mpr nc)))]
  rfl

theorem visibility_move (T : Clifford X Y) (f : X → ℂ) (u : Label X) :
    visibility (T.map f) (T.lab u)=visibility f u := by
  rw [visibility,visibility,T.coeff_mod,T.mass_eq]

omit [AddCommGroup X] in
theorem zero_residue (hf : f≠0) (h : mass g=mass f) (e : ‖bracket f g‖^2=mass f^2) :
    ∃ c : ℂ,g=c • f := by
  let c := bracket f g
  let a := (mass f:ℂ)
  have an : a≠0 := by unfold a;exact_mod_cast (mass_pos hf).ne'
  have i : conj c*c=a^2 := by
    rw [Complex.conj_mul',← Complex.ofReal_pow,show ‖c‖^2=_ from e,Complex.ofReal_pow]
  have l : bracket g f=conj c := (bracket_symm f g).symm
  have d := bracket_self (a • g-c • f)
  have z : a • g-c • f=0 := by
    apply (mass_zero _).mp
    apply Complex.ofReal_injective
    have sub (u v w : X → ℂ) : bracket u (v-w)=bracket u v-bracket u w := by
      simp [bracket,mul_sub,sum_sub_distrib]
    have sb (u v w : X → ℂ) : bracket (u-v) w=bracket u w-bracket v w := by
      simp [bracket,sub_mul,sum_sub_distrib]
    rw [← d,sb,sub,sub,bracket_scale_left,bracket_scale_left,bracket_scale_left,bracket_scale_left,
      bracket_scale,bracket_scale,bracket_scale,bracket_scale,bracket_self,bracket_self,h,l,
      show conj a=a from Complex.conj_ofReal _,Complex.ofReal_zero]
    change a*(a*a)-a*(c*conj c)-(conj c*(a*c)-conj c*(c*a))=0
    linear_combination -a*i
  exact ⟨a⁻¹*c,by rw [mul_smul,← sub_eq_zero.mp z,inv_smul_smul₀ an]⟩

theorem visibility_one (hf : f≠0) :
    visibility f u=1 ↔ u∈modes f := by
  rw [visibility,div_eq_iff (pow_ne_zero 2 (mass_pos hf).ne'),one_mul]
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨_,e⟩ := zero_residue hf (shift_mass u f) h
    exact eigen_mem hf e
  rintro ⟨a,_,t⟩
  rw [energy,coeff,t,bracket_scale,bracket_self,norm_mul,mul_pow,eigen_unit hf t,one_mul,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

end
end AbelPauli
#print axioms AbelPauli.visibility_one
#print axioms AbelPauli.visibility_move
