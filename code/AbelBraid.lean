import AbelPower
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

variable {V : Type} [AddCommGroup V] [Module ℂ V] {q : ℂ} {U D : Module.End ℂ V}

theorem pass_pow (h : U*D = q • (D*U)) (n : ℕ) :
    U*D^n = q^n • (D^n * U) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← mul_assoc,ih,smul_mul_assoc,mul_assoc,h,mul_smul_comm,
      smul_smul,← mul_assoc,pow_succ]

theorem braid_pow (h : U*D = q • (D*U)) (n : ℕ) :
    (D*U)^n = q^(n.choose 2) • (D^n * U^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',ih,mul_smul_comm,mul_assoc,← mul_assoc U,pass_pow h n,
      smul_mul_assoc,mul_smul_comm,smul_smul,← mul_assoc D,← mul_assoc D,mul_assoc (D*D^n),
      Nat.choose_succ_succ,Nat.choose_one_right,add_comm n (n.choose (Nat.succ 1)),pow_add,pow_succ' D,pow_succ' U]

theorem pow_on {x : V} {a : ℂ} (h : U x = a • x) (n : ℕ) :
    (U^n) x = a^n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply,h,map_smul,ih,smul_smul,pow_succ']

omit [Fintype X] [AddCommGroup X] in
theorem triangle_phase {a b : ℂ} {x y : X → ℂ} {U D : Module.End ℂ (X → ℂ)}
    {n : ℕ} (hy : y≠0) (ha : a≠0) (hb : b≠0)
    (h : U*D = q • (D*U)) (e : U x=a • y)
    (t : (U^n) x=a^n • x) (s : (D^n) y=b^n • y)
    (r : ((D*U)^n) x=(a*b)^n • x) : q^(n.choose 2+n)=1 := by
  have k := congrArg U r
  rw [braid_pow h,LinearMap.smul_apply,Module.End.mul_apply,t,
    map_smul,map_smul,map_smul,← Module.End.mul_apply,pass_pow h,
    LinearMap.smul_apply,Module.End.mul_apply,e,map_smul,s,map_smul,e] at k
  simp only [smul_smul,mul_pow] at k
  have eq := scalar_unique hy k
  have h0 := mul_ne_zero (mul_ne_zero (pow_ne_zero n ha) (pow_ne_zero n hb)) ha
  apply mul_right_cancel₀ h0
  rw [pow_add,one_mul]
  linear_combination eq

theorem twice_phase {p : ℕ} (hp : 0<p) (hq : q^(p*p) = 1)
    (t : q^((2*p).choose 2+2*p)=1) : q^p=1 := by
  have e : (2*p).choose 2+2*p=p*p*2+p := by
    rw [Nat.choose_two_right,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    have u : 2*p-1+1=2*p := by omega
    nlinarith [congrArg (fun k => p*k) u]
  rwa [e,pow_add,pow_mul,hq,one_pow,one_mul] at t

omit [Fintype X] in
theorem op_swap (u v : Label X) : op u * op v = skew u v • (op v * op u) :=
  LinearMap.ext fun f => swap u v f

omit [Fintype X] in
theorem op_add (u v : Label X) : op u * op v = v.2 u.1 • op (u+v) :=
  LinearMap.ext fun f => compose u v f

omit [Fintype X] in
theorem op_power (u : Label X) (n : ℕ) :
    op u ^ n = u.2 u.1 ^ (n.choose 2) • op (n • u) := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.choose_zero_succ,one_smul,zero_nsmul]
    exact LinearMap.ext fun f => (shift_zero f).symm
  | succ n ih =>
    rw [pow_succ,ih,smul_mul_assoc,op_add,smul_smul,Prod.smul_fst,AddChar.map_nsmul_eq_pow,
      Nat.choose_succ_succ,Nat.choose_one_right,add_comm n (n.choose (Nat.succ 1)),pow_add,succ_nsmul]

end
end AbelPauli
#print axioms AbelPauli.triangle_phase
#print axioms AbelPauli.twice_phase
