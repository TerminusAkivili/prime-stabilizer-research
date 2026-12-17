import HepWords

namespace Heptad
open Finset RankTransfer ComplexConjugate AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open SevenBits (bit wt pm)
open SevenFlags (Labels phase)
open scoped Classical BigOperators
noncomputable section
variable {n i j a b c d r u v w : ℕ}
variable {x y : ℂ} {ψ : Inp} {f g : Reg → ℂ} {s t : Code Reg}
   {A : Op Reg Out} {l m : Labels}

open SevenFlags (clock)
open SevenSieve (comm)
open SevenAction (power)
open Complex (I)

def obs (a : ℕ) : Op Reg Reg := (phaseI a)⁻¹ • op (lab a)

theorem phase_ne (a : ℕ) : phaseI a≠0 := pow_ne_zero _ Complex.I_ne_zero

theorem obs_src (a w : ℕ) (f : Reg → ℂ) :
    obs a f (bin 7 (w ^^^ sh a))=I ^ power a w*f (bin 7 w) := by
  change (phaseI a)⁻¹*((lab a).2 _*f (bin 7 _+(lab a).1))=_
  rw [bin_xor]
  change (phaseI a)⁻¹*((lab a).2 (bin 7 w+(lab a).1)*f (bin 7 w+(lab a).1+(lab a).1))=_
  rw [add_assoc,twice,add_zero,AddChar.map_add_eq_mul,← square]
  have e : (lab a).2 (bin 7 w)=I^(2*wt (w &&& clock a)) := by
    change χ (dot (bin 7 (clock a)) (bin 7 w))=_
    rw [flip,dot7,chi_pow]
  rw [e,power,pow_add,← mul_assoc,← mul_assoc,← mul_assoc]
  change _=phaseI a*_ * _
  field_simp [phase_ne]

theorem obs_dst (a w : ℕ) (f : Reg → ℂ) :
    obs a f (bin 7 w)=I ^ power a (w ^^^ sh a)*f (bin 7 (w ^^^ sh a)) := by
  rw [← obs_src,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem obs_mul (h : comm a b=true) (f : Reg → ℂ) :
    obs (SevenSieve.mul a b) f=obs a (obs b f) := by
  change (phaseI _)⁻¹ • shift _ f= (phaseI a)⁻¹ • shift _ ((phaseI b)⁻¹ • shift _ f)
  rw [lab_mul h,shift_scale,compose,smul_smul,smul_smul,← mul_inv,signed_mul h,
    mul_inv, mul_assoc,mul_comm (phaseI _)⁻¹,← mul_assoc,inv_mul_cancel₀ (dne _ _),one_mul]

theorem Fits.total {M : Type} [AddCommMonoid M] (h : Fits s l) (f : ℕ → M)
    (g : s.group → M) (e : ∀ a (h : Signed s a),f a=g ⟨lab a,h.mem⟩) :
    (l.map f).sum=∑ u:s.group,g u := by
  rw [← List.sum_toFinset _ h.nd,h.set,word_sum s f g e]

theorem Fits.average (h : Fits s l) (f : Reg → ℂ) :
    (l.map fun a => obs a f).sum=(Fintype.card s.group:ℂ) • s.proj f := by
  rw [Code.proj,Lift.on_vec,smul_inv_smul₀ (by exact_mod_cast Fintype.card_ne_zero)]
  refine h.total _ _ ?_
  intro a e
  change (phaseI a)⁻¹ • shift (lab a) f=_
  simp only [Lift.phase,AddChar.zero_apply,div_one,e.phase]

theorem Fits.read (h : Fits s l) (f : Reg → ℂ) (v : Reg) :
    (l.map fun a => obs a f v).sum=(Fintype.card s.group:ℂ)*s.proj f v := by
  have e := congrFun (h.average f) v
  simpa only [← List.sum_toFinset _ h.nd,sum_apply,Pi.smul_apply,smul_eq_mul] using e

end

end Heptad
#print axioms Heptad.obs_src
#print axioms Heptad.obs_mul
#print axioms Heptad.Fits.average
