import HepDecoder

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

open SevenDecoderTest (orderY)
open SevenUniversal (signAt shiftBy)
open Complex (I)

def observable {M : Type} [AddCommGroup M] (u : Label M) (α : ℂ) (f : M → ℂ) :=
  α⁻¹ • shift u f

theorem involutive {M : Type} [AddCommGroup M] {u : Label M} {α : ℂ} (n : α≠0)
    (s : α*α=u.2 u.1) (k : u+u=0) (f : M → ℂ) :
    observable u α (observable u α f)=f := by
  rw [observable,observable,shift_scale,compose,k,shift_zero,← s,mul_smul,
    inv_smul_smul₀ n,inv_smul_smul₀ n]

def outObs (a : ℕ) : Op Out Out := (I^orderY a)⁻¹ • op (tag 3 a)

theorem out_square (e : a<64) : I^orderY a * I^orderY a=(tag 3 a).2 (tag 3 a).1 := by
  have w : I^orderY a=I^wt ((a%8) &&& (a/8)) := SevenAction.fourth _
  rw [w,← pow_add,← two_mul,← chi_pow]
  exact (chi_nat _).trans (sign_at e (a%8)).symm

theorem out_src (h : a<64) (w : ℕ) (v : Out → ℂ) :
    outObs a v (bin 3 (shiftBy a w))=I^orderY a*signAt a w*v (bin 3 w) := by
  let u := tag 3 a
  rw [bin_move]
  change (I^orderY a)⁻¹*(u.2 (bin 3 w+u.1)*v (bin 3 w+u.1+u.1))=_
  rw [add_assoc,twice,add_zero,AddChar.map_add_eq_mul,← out_square h,sign_at h w]
  field_simp [Complex.I_ne_zero]

theorem out_bracket (h : a<64) (v : Out → ℂ) :
    bracket v (outObs a v)=I^orderY a*SevenLogical.amplitude (coordinates v) a := by
  have e := Equiv.sum_comp (Equiv.addRight (tag 3 a).1) (fun x => conj (v x)*outObs a v x)
  rw [bracket,← e,wire_sum,SevenLogical.amplitude,← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range,mul_sum]
  apply sum_congr rfl
  intro w _
  simp only [Equiv.coe_addRight,← bin_move,out_src h,coordinates]
  ring

theorem obs_invol (q : ℕ) (f : Reg → ℂ) : obs q (obs q f)=f :=
  involutive (phase_ne q) (square q)
    (by rw [← two_nsmul];exact (binary 7).labels _) f
theorem out_invol (h : a<64) (f : Out → ℂ) : outObs a (outObs a f)=f :=
  involutive (pow_ne_zero _ Complex.I_ne_zero) (out_square h)
    (by rw [← two_nsmul];exact (binary 3).labels _) f

theorem sign_link (n : A≠0) (h : a<64) (p : links A (lab u) (tag 3 a)) :
    ∃ s : ℕ,∀ f,A (obs u f)=(pm s:ℂ) • outObs a (A f) := by
  obtain ⟨b,e,k⟩ := link_iff.mp p
  let c := (phaseI u)⁻¹*b⁻¹*I^orderY a
  have t (f) : A (obs u f)=c • outObs a (A f) := by
    change A ((phaseI u)⁻¹ • shift (lab u) f)=c • ((I^orderY a)⁻¹ • shift (tag 3 a) (A f))
    rw [map_smul,k,smul_smul]
    unfold c
    rw [mul_inv_cancel_right₀ (pow_ne_zero _ Complex.I_ne_zero),mul_smul,inv_smul_smul₀ e]
  obtain ⟨f,nf⟩ : ∃ f,A f≠0 := by by_contra! z;exact n (LinearMap.ext z)
  have j := t (obs u f)
  rw [obs_invol,t f,map_smul,out_invol h,smul_smul,← sq] at j
  have q : c^2=(1:ℂ)^2 := by
    rw [one_pow]
    exact scalar_unique nf (j.symm.trans (one_smul _ _).symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with q|q
  · exact ⟨0,by simpa only [q,show pm 0=1 by decide,Int.cast_one] using t⟩
  exact ⟨1,by simpa only [q,show pm 1= -1 by decide,Int.cast_neg,Int.cast_one] using t⟩

end

end Heptad
#print axioms Heptad.out_bracket
#print axioms Heptad.sign_link
