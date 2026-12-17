import AbelBinary
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

variable {p : ℕ} [Fact p.Prime]

omit [Fintype X] [Fact p.Prime] in
theorem char_power (h : ∀ x : X, p • x=0) (a : Dual X) : p • a=0 := by
  ext x : 1
  rw [AddChar.nsmul_apply,← AddChar.map_nsmul_eq_pow,h,AddChar.map_zero_eq_one]
  rfl

theorem prime_multiplier (p : ℕ) [Fact p.Prime] (X : Type) [AddCommGroup X] [Fintype X] :
    ∃ n r : ℕ, n % p = 1 ∧ ∀ x : X, p^r • (n • x) = 0 := by
  let M := Fintype.card X
  let r := M.factorization p
  let b := M / p^r
  have nd : ¬p ∣ b := Nat.not_dvd_ordCompl (Fact.out : p.Prime) Fintype.card_ne_zero
  have nb : (b:ZMod p)≠0 := mt (ZMod.natCast_eq_zero_iff b p).mp nd
  let t := (b:ZMod p)⁻¹.val
  refine ⟨b*t,r,?_,?_⟩
  · have e : ((b*t:ℕ):ZMod p)=1 := by
      rw [Nat.cast_mul]
      change (b:ZMod p)*((↑((b:ZMod p)⁻¹.val)):ZMod p)=1
      rw [ZMod.natCast_zmod_val,mul_inv_cancel₀ nb]
    rw [← ZMod.val_natCast,e,ZMod.val_one]
  intro x
  have e : p^r*b=M := Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)
  rw [← mul_smul,← mul_assoc,e,mul_comm, mul_smul,show M • x=0 from card_nsmul_eq_zero,smul_zero]

omit [Fintype X] [Fact p.Prime] in
theorem one_mod {n : ℕ} (hn : n%p=1) {x : X} (e : p • x=0) : n • x=x := by
  conv_lhs => lhs; rw [← Nat.mod_add_div n p]
  rw [hn,add_smul,one_smul,mul_comm p,mul_smul,e,smul_zero,add_zero]

omit [Fintype X] [Fact p.Prime] in
theorem common_zero {u v : Label X} (free : ∀ x ∈ killed p (Label X),
    skew u x=1 → skew v x=1 → x=0)
    {r : ℕ} {x : Label X} (small : p^r • x=0)
    (h : skew u x=1) (t : skew v x=1) : x=0 := by
  have sub : ∀ n : ℕ, p^n • x=0 → x=0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro he
      apply ih
      apply free
      · rwa [mem_killed,← mul_smul,← pow_succ']
      · rw [AddChar.map_nsmul_eq_pow,h,one_pow]
      · rw [AddChar.map_nsmul_eq_pow,t,one_pow]
  exact sub r small

omit [Fintype X] in
theorem skew_pow (u v : Label X) (n : ℕ) : skew (n • u) v = skew u v ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,skew_hom,ih,pow_succ]

omit [Fintype X] in
theorem skew_transfer (u v : Label X) (n : ℕ) :
    skew (n • u) v = skew u (n • v) := by rw [skew_pow,AddChar.map_nsmul_eq_pow]

end
end AbelPauli
#print axioms AbelPauli.prime_multiplier
#print axioms AbelPauli.common_zero
