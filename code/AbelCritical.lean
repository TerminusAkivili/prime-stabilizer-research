import AbelBits
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

theorem split_order (n : ℕ) (h : 1<n) (np : ¬n.Prime)
    (sq : ∀ p : ℕ, p.Prime → ¬p*p ∣ n) :
    ∃ p m, n=p*m ∧ p.Prime ∧ 1<m ∧ p.Coprime m ∧ (m.Prime → p<m) := by
  let p := n.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨m,hm⟩ : p ∣ n := Nat.minFac_dvd n
  have big : 1<m := by
    have k : m≠1 := by intro e; rw [hm,e,mul_one] at np; exact np pp
    have t : m≠0 := by intro e; rw [e,mul_zero] at hm;omega
    omega
  have nd : ¬ p ∣ m := fun d => sq p pp (hm.symm ▸ mul_dvd_mul_left p d)
  refine ⟨p,m,hm,pp,big,pp.coprime_iff_not_dvd.mpr nd,fun _ => ?_⟩
  exact lt_of_le_of_ne (Nat.minFac_le_of_dvd big (hm.symm ▸ dvd_mul_left m p))
    (fun k => nd (k ▸ dvd_refl _))

theorem split_cyclic {p m n : ℕ} (h : n=p*m) (c : p.Coprime m) :
    Nonempty (ZMod n ≃+ ZMod p × ZMod m) := by
  subst n
  exact ⟨(ZMod.chineseRemainder c).toAddEquiv⟩

theorem Critical.prime (h : Critical f) (hn : 1<Fintype.card X) :
    (Fintype.card X).Prime := by
  by_contra np
  rcases h.shape with c|⟨odd,⟨e⟩⟩
  · obtain ⟨e⟩ := c
    have hc : IsAddCyclic X := e.isAddCyclic.mpr (by infer_instance)
    have sq (p : ℕ) (hp : p.Prime) : ¬p*p ∣ Fintype.card X := by
      letI := Fact.mk hp
      exact h.no_square hc p
    obtain ⟨p,m,eq,pp,hm,cp,small⟩ := split_order _ hn np sq
    letI : NeZero p := ⟨pp.ne_zero⟩
    letI : NeZero m := ⟨by omega⟩
    obtain ⟨l⟩ := split_cyclic eq cp
    have s := h.relabel (e.trans l)
    have a : (Fintype.card (ZMod p)).Prime := by rwa [ZMod.card]
    by_cases t : m.Prime
    · exact s.distinct a (by rwa [ZMod.card]) (by rw [ZMod.card,ZMod.card];exact small t)
    have sm (q : ℕ) (hq : q.Prime) (j : q*q∣m) : False :=
      sq q hq (j.trans (eq.symm ▸ dvd_mul_left m p))
    obtain ⟨q,r,er,pq,hr,cq,_⟩ := split_order _ hm t sm
    letI : NeZero q := ⟨pq.ne_zero⟩
    letI : NeZero r := ⟨by omega⟩
    obtain ⟨k⟩ := split_cyclic er cq
    apply (s.relabel ((AddEquiv.refl _).prodCongr k)).triple a
    · rwa [ZMod.card]
    · rwa [ZMod.card]
    · rw [ZMod.card,ZMod.card]
      exact cp.of_dvd_right (er.symm ▸ dvd_mul_left r q)
    rwa [ZMod.card,ZMod.card]
  let Z := multiples 2 X
  have t := h.relabel e
  by_cases small : Fintype.card Z=1
  · obtain ⟨x,hx⟩ := Fintype.card_eq_one_iff.mp small
    letI : Unique Z := ⟨⟨x⟩,hx⟩
    exact (t.relabel (AddEquiv.prodUnique (N:=Z))).two
  have k : 1 < Fintype.card Z := lt_of_le_of_ne Fintype.card_pos (Ne.symm small)
  have p : (Fintype.card Bit).Prime := by rw [ZMod.card];decide
  have cp : (Fintype.card Bit).Coprime (Fintype.card Z) := by
    rw [p.coprime_iff_not_dvd,ZMod.card];exact odd
  exact (t.relabel AddEquiv.prodAssoc).triple p p k cp cp

end
end AbelPauli
#print axioms AbelPauli.Critical.prime
