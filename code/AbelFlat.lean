import AbelSupport
import DistinctPrimes
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

def phaseOrder (p : ℕ) := if p=2 then 4 else p

theorem phase_dvd {p : ℕ} (hp : p.Prime) :
    p ∣ phaseOrder p ∧ p ∣ (phaseOrder p).choose 2 := by
  rcases hp.eq_two_or_odd with e|e
  · rw [e];decide
  have ne : p≠2 := by omega
  rw [phaseOrder,if_neg ne,Nat.choose_two_right]
  have t : p-1=p/2*2 := by omega
  rw [t,← mul_assoc,Nat.mul_div_cancel _ (by decide : 0<2)]
  exact ⟨dvd_refl _,dvd_mul_right _ _⟩

theorem phase_eq (p : (Fintype.card X).Prime) (hf : f≠0) {u : Label X}
    {a : ℂ} (h : shift u f = a • f) : a ^ phaseOrder (Fintype.card X)=1 := by
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := phase_dvd p
  have k := pow_on (U:=op u) h (phaseOrder (Fintype.card X))
  rw [op_power,ht,pow_mul,← AddChar.map_nsmul_eq_pow,card_nsmul_eq_zero,
    AddChar.map_zero_eq_one,one_pow,one_smul,
    show phaseOrder (Fintype.card X) • u=0 by
      rw [hs,mul_comm,mul_smul,label_nsmul];exact nsmul_zero s] at k
  exact scalar_unique hf (k.symm.trans ((shift_zero f).trans (one_smul ℂ f).symm))

theorem Ray.flat_phase (hf : Ray f) (p : (Fintype.card X).Prime)
    {x y : X} (hx : f x≠0) (hy : f y≠0) :
    f x ^ phaseOrder (Fintype.card X) = f y ^ phaseOrder (Fintype.card X) := by
  obtain ⟨u,a,_,e,t⟩ := move_eq (hf.diff hx hy)
  have k := congrArg (fun z => z ^ phaseOrder (Fintype.card X)) t
  dsimp only at k
  rw [mul_pow,mul_pow,phase_eq p hf.1 e,one_mul,
    show u.2 x ^ phaseOrder (Fintype.card X)=1 by
      obtain ⟨s,hs⟩ := (phase_dvd p).1
      rw [hs,pow_mul,← AddChar.map_nsmul_eq_pow,card_nsmul_eq_zero,AddChar.map_zero_eq_one,one_pow],
    one_mul] at k
  exact k.symm

theorem is_flat (p : (Fintype.card X).Prime) (e : f≠0 → Ray f) :
    DistinctPrimes.Flat (phaseOrder (Fintype.card X)) f := by
  have h {x : X} (hx : f x≠0) := e (fun k => hx (congrFun k x))
  exact ⟨fun _ _ hn hx hy => (h hx).full p hn hx hy,
    fun _ _ hx hy => (h hx).flat_abs hx hy,fun _ _ hx hy => (h hx).flat_phase p hx hy⟩

theorem common_bra (p : (Fintype.card X).Prime) (hf : Ray f) (hg : Ray g) :
    ∃ a, Ray a ∧ bracket a f≠0 ∧ bracket a g≠0 := by
  by_cases h : ∃ x, f x≠0 ∧ g x≠0
  · obtain ⟨x,hx,kx⟩ := h
    exact ⟨point x,ray_point x,by simpa [bracket,point] using hx,by simpa [bracket,point] using kx⟩
  have k (a b : X → ℂ) (ha : Ray a) (hb : Ray b) (t : ¬∃ x, a x≠0 ∧ b x≠0) :
      bracket (fun x => (0:Dual X) x) a ≠0 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp ha.1
    obtain ⟨y,hy⟩ := Function.ne_iff.mp hb.1
    unfold bracket
    rw [sum_eq_single x]
    · simpa using hx
    · intro z _ ne
      have e : a z=0 := by
        by_contra nz
        exact t ⟨y,ha.full p ne nz hx y,hy⟩
      simp [e]
    · simp
  exact ⟨_,ray_char 0,k f g hf hg h,k g f hg hf (fun ⟨x,a,b⟩ => h ⟨x,b,a⟩)⟩

end
end AbelPauli
#print axioms AbelPauli.Ray.flat_phase
#print axioms AbelPauli.common_bra
