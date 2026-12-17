import HepDot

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
open SevenSieve (comm mul)

abbrev lab := tag 7
abbrev sh := SevenFlags.shift
abbrev phaseI (a : ℕ) := Complex.I ^ phase a

theorem tag_eq : tag n a=tag n b ↔
    a % 2^n=b % 2^n ∧ a/2^n%2^n=b/2^n%2^n := by
  rw [tag,tag,(axes n).injective.eq_iff,Prod.mk.injEq]
  have t (x y : ℕ) : bin n (x%2^n)=bin n (y%2^n) ↔ x%2^n=y%2^n :=
    ⟨bin_inj (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)),congrArg _⟩
  rw [t,t]

@[simp] theorem tag_zero (n : ℕ) : tag n 0=0 := by
  simp [tag]

theorem lab_eq : lab a=lab b ↔ a%16384=b%16384 := by
  unfold lab;rw [tag_eq];norm_num;omega

theorem lab_lt (u : Label Reg) : ∃ a,a<16384 ∧ lab a=u := tags 7 u

theorem lab_zero : lab a=0 ↔ a%16384=0 := by
  rw [← tag_zero 7]
  exact lab_eq

theorem lab_add (a b : ℕ) : lab (a ^^^ b)=lab a+lab b := by
  rw [← show lab ((a ^^^ b)%16384)=lab (a ^^^ b) by rw [lab_eq,Nat.mod_mod]]
  change axes 7 (bin 7 (sh _),bin 7 (clock _)) =
    axes 7 (bin 7 (sh a),bin 7 (clock a))+axes 7 (bin 7 (sh b),bin 7 (clock b))
  rw [show sh _=sh a ^^^ sh b from (SevenProduct.axes a b).1,(SevenProduct.axes a b).2,
    bin_xor,bin_xor,← map_add]
  rfl

theorem lab_mul (h : comm a b=true) : lab (mul a b)=lab a+lab b := by
  rw [← lab_add,lab_eq,SevenAction.unsigned _ _ h]

theorem coupling (a b : ℕ) : (lab b).2 (lab a).1=χ (wt (sh a &&& clock b):B) := by
  change χ (dot (bin 7 (clock b)) (bin 7 (sh a)))=_
  rw [flip,dot7]

theorem chi_eq (a : ℕ) : χ (a:B)=1 ↔ a%2=0 := by
  rw [← χ.map_zero_eq_one,(ZMod.injective_stdAddChar).eq_iff]
  constructor
  · intro h;simpa [ZMod.val_natCast] using congrArg ZMod.val h
  intro h;rw [← ZMod.natCast_mod a 2,h,Nat.cast_zero]

theorem compatible : skew (lab a) (lab b)=1 ↔ comm a b=true := by
  change (lab b).2 (lab a).1*(lab a).2 (-(lab b).1)=1 ↔ _
  rw [minus (lab b).1,coupling,coupling,← AddChar.map_add_eq_mul,← Nat.cast_add,chi_eq]
  exact beq_iff_eq.symm

theorem square (a : ℕ) : phaseI a*phaseI a=(lab a).2 (lab a).1 := by
  rw [phaseI,← pow_add,← two_mul,← chi_pow,coupling]
  simp only [phase,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,show (2:B)=0 by decide,zero_mul,add_zero]

theorem signed_mul (h : comm a b=true) :
    phaseI a*phaseI b=(lab b).2 (lab a).1*phaseI (mul a b) := by
  have e : phaseI (mul a b)=phaseI a*phaseI b*(lab b).2 (lab a).1 := by
    rw [coupling,chi_pow,phaseI,phaseI,phaseI,← pow_add,← pow_add,
      ← SevenAction.fourth,← SevenAction.fourth (phase a+phase b+2*wt (sh a &&& clock b))]
    unfold SevenMatrix.unit
    rw [SevenAction.phases _ _ h]
  rw [e,mul_left_comm,coupling,← AddChar.map_add_eq_mul,
    show ∀ s : B,s+s=0 by decide,AddChar.map_zero_eq_one,mul_one]

theorem mul_bound (h : comm a b=true) : mul a b<32768 := by
  have t := SevenProduct.even a b h
  unfold SevenSieve.mul
  dsimp only
  omega

end

end Heptad
#print axioms Heptad.compatible
#print axioms Heptad.signed_mul
#print axioms Heptad.lab_eq
