import SynthRoot
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
    [AddCommGroup Z] [Fintype Z] {f g : X → ℂ} {A : Op X Y} {B : Op Y Z}
    {u : Label X}

omit [Fintype X] in
theorem iterate (e : shift u f=z • f) (n : ℕ) :
    (u.2 u.1)^(n.choose 2) • shift (n • u) f=z^n • f := by
  induction n with
  | zero => simp
  | succ n ih =>
    have v := congrArg (shift u) ih
    rw [shift_scale,compose,shift_scale,e,smul_smul,smul_smul] at v
    rw [Nat.choose, Nat.choose_one_right,add_comm n (n.choose 2),pow_add, pow_succ z,
      succ_nsmul',show u.2 u.1^n=(n • u).2 u.1 from (AddChar.nsmul_apply _ _ _).symm]
    exact v

omit [Fintype X] [Fact p.Prime] in
theorem char_root (e : Elementary p X) (d : Dual X) (a : X) : d a^p=1 := by
  rw [← AddChar.map_nsmul_eq_pow,e,AddChar.map_zero_eq_one]

omit [Fintype X] in
theorem shift_root (e : Elementary p X) (h : f≠0) (k : shift u f=z • f) :
    z^period p=1 := by
  have v := iterate k p
  rw [e.labels,shift_zero] at v
  have a := scalar_unique h v.symm
  have b := char_root e u.2 u.1
  rcases (Fact.out:p.Prime).eq_two_or_odd with r|r
  · subst p
    rw [show period 2=2*2 by rfl,pow_mul,a]
    simpa using b
  rw [period,if_neg (by omega),a,Nat.choose_two_right]
  obtain ⟨k,g⟩ : ∃ k,p-1=k*2 := ⟨p/2,by omega⟩
  rw [g,← mul_assoc,Nat.mul_div_cancel _ (by decide : 0<2),pow_mul,b,one_pow]

theorem ratio_root (e : Elementary p X) (h : Ray f) {x y : X}
    (nx : f x≠0) (ny : f y≠0) : (f y/f x)^period p=1 := by
  obtain ⟨u,a,_,k,r⟩ := move_eq (h.diff nx ny)
  have c := congrArg (fun z : ℂ => z^period p) r
  have d : u.2 x^period p=1 := by
    obtain ⟨i,g⟩ := period_dvd p
    rw [g,pow_mul,char_root e,one_pow]
  dsimp only at c
  rw [mul_pow,mul_pow,d,shift_root e h.1 k,one_mul,one_mul] at c
  rw [div_pow,c,div_self (pow_ne_zero _ nx)]

theorem axes (e : Elementary p X) : ∃ k : ℕ,Fintype.card X=p^k := by
  letI := AddCommGroup.zmodModule e
  exact ⟨Module.finrank (ZMod p) X,by rw [Module.card_eq_pow_finrank (K:=ZMod p),ZMod.card]⟩

theorem inverse_card (e : Elementary p X) : (Fintype.card X:ℂ)⁻¹∈ringP p := by
  obtain ⟨k,h⟩ := axes e
  rw [h,Nat.cast_pow,← inv_pow]
  exact (ringP p).pow_mem (inverse_R p) _

end
end Synthesis
#print axioms Synthesis.iterate
#print axioms Synthesis.shift_root
#print axioms Synthesis.ratio_root
#print axioms Synthesis.axes
