import AbelBend
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

variable {p N : ℕ}

theorem prime_depth (hp : p.Prime) {u : X} (h : p • u = 0) (k : u≠0) :
    ∃ n : ℕ, ∃ v : X, p^n • v=u ∧ u ∉ multiples (p^(n+1)) X := by
  let P (n : ℕ) := u ∈ multiples (p^n) X
  have small (n : ℕ) (e : P n) : n < Nat.card X := by
    obtain ⟨v,t⟩ := (mem_multiples _ _).mp e
    have dv : addOrderOf v ∣ p^(n+1) := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero,pow_succ',mul_smul,t,h]
    obtain ⟨m,hm,eq⟩ := (Nat.dvd_prime_pow hp).mp dv
    have lt : n<m := by
      by_contra! le
      apply k
      rw [← t,← addOrderOf_dvd_iff_nsmul_eq_zero,eq]
      exact pow_dvd_pow _ le
    exact lt_of_lt_of_le (lt_trans lt Nat.lt_two_pow_self)
      ((Nat.pow_le_pow_left hp.two_le m).trans (eq ▸ addOrderOf_le_card (x:=v)))
  let n := Nat.findGreatest P (Nat.card X)
  have pn : P n := Nat.findGreatest_spec (Nat.zero_le _) (show P 0 from ⟨u,by
    change p^0 • u=u; simp⟩)
  obtain ⟨v,e⟩ := (mem_multiples _ _).mp pn
  exact ⟨n,v,e,Nat.findGreatest_is_greatest (Nat.lt_succ_self n) (small n pn)⟩

omit [Fintype X] in
theorem phase_coord [NeZero N] {c : Dual X} (t : N • c=0) :
    ∃ h : X →+ ZMod N, ∀ x, ZMod.stdAddChar (h x) = c x := by
  have p (x : X) : c x ^ N=1 := DFunLike.congr_fun t x
  choose k e using fun x => root_index (p x)
  refine ⟨⟨⟨k,?_⟩,?_⟩,e⟩
  · apply ZMod.injective_stdAddChar
    rw [e,AddChar.map_zero_eq_one,AddChar.map_zero_eq_one]
  intro x y
  apply ZMod.injective_stdAddChar
  change ZMod.stdAddChar (k (x+y))=ZMod.stdAddChar (k x+k y)
  rw [AddChar.map_add_eq_mul,e,e,e,AddChar.map_add_eq_mul]

theorem axis_coord [Fact p.Prime] (n : ℕ) {v : X}
    (h : p^n • v ∉ multiples (p^(n+1)) X) :
    ∃ e : X →+ ZMod (p^(n+1)), e v=1 := by
  obtain ⟨c,ne,t⟩ := separate _ h
  let N := p^(n+1)
  have a : N • c = 0 := by
    apply DFunLike.ext; intro x
    rw [AddChar.nsmul_apply,← AddChar.map_nsmul_eq_pow]
    exact t _ ⟨x,rfl⟩
  obtain ⟨k,s⟩ := phase_coord a
  have b : ¬p ∣ (k v).val := by
    rintro ⟨m,hm⟩
    apply ne
    rw [← s,map_nsmul,nsmul_eq_mul]
    have eq : (p^n:ZMod N)*k v = 0 := by
      conv_lhs => rhs; rw [← ZMod.natCast_zmod_val (k v),hm,Nat.cast_mul]
      rw [← mul_assoc,← pow_succ,← Nat.cast_pow,show (↑(p^(n+1)):ZMod N)=0 by
        exact CharP.cast_eq_zero (ZMod N) N,zero_mul]
    rw [Nat.cast_pow,eq,AddChar.map_zero_eq_one]
  have u : IsUnit (k v) := by
    rw [← ZMod.natCast_zmod_val (k v),ZMod.isUnit_iff_coprime]
    exact ((Nat.Prime.coprime_iff_not_dvd (Fact.out:p.Prime)).mpr b).symm.pow_right _
  exact ⟨(AddMonoidHom.mulRight (↑u.unit⁻¹:ZMod N)).comp k,u.mul_val_inv⟩

end
end AbelPauli
#print axioms AbelPauli.prime_depth
#print axioms AbelPauli.axis_coord
