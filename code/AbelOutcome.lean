import AbelSquareFree
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

/-- A nonzero outcome of an orthogonal projective measurement. -/
structure Outcome (u : Label X) (f g : X → ℂ) : Prop where
  nz : g≠0
  orth : ∃ a : ℂ, shift u g=a • g ∧
    ∀ h : X → ℂ, shift u h=a • h → bracket h f=bracket h g

variable {u : Label X} {a : ℂ} {H : AddSubgroup (Label X)}

omit [Fintype X] in
theorem agree_axis (e : shift u f=a • f) (t : shift u g=a • g) :
    ∀ v ∈ AddSubgroup.zmultiples u, ∃ b : ℂ, shift v f=b • f ∧ shift v g=b • g := by
  have ne (v w : Label X) : w.2 v.1 ≠ 0 := by
    intro h
    have s := back w.2 v.1
    simp [h] at s
  let M : AddSubgroup (Label X) := {
    carrier := {v | ∃ b : ℂ, shift v f=b • f ∧ shift v g=b • g}
    zero_mem' := ⟨1,by simp⟩
    add_mem' := by
      rintro v w ⟨b,hb,kb⟩ ⟨c,hc,kc⟩
      refine ⟨(w.2 v.1)⁻¹ * (c*b),?_,?_⟩
      · rw [mul_smul,mul_smul,← hb,← shift_scale,← hc,compose,inv_smul_smul₀ (ne v w)]
      · rw [mul_smul,mul_smul,← kb,← shift_scale,← kc,compose,inv_smul_smul₀ (ne v w)]
    neg_mem' := by
      rintro v ⟨b,hb,kb⟩
      have k (f : X → ℂ) (h : shift v f=b • f) :
          shift (-v) f = (b⁻¹ * v.2 (-v.1)) • f := by
        have t := compose (-v) v f
        rw [h,shift_scale,neg_add_cancel,shift_zero] at t
        by_cases nb : b=0
        · have z : f=0 := by
            rw [nb,zero_smul] at t
            exact (smul_eq_zero.mp t.symm).resolve_left (ne (-v) v)
          rw [z,smul_zero]
          exact (op _).map_zero
        rw [mul_smul,show v.2 (-v.1) • f = b • shift (-v) f from t.symm,inv_smul_smul₀ nb]
      exact ⟨_,k _ hb,k _ kb⟩ }
  exact fun _ h => AddSubgroup.zmultiples_le.mpr (show u∈M from ⟨_,e,t⟩) h

theorem Outcome.projected (h : Outcome u f g) (l : Lift (AddSubgroup.zmultiples u)) :
    ∃ w, g=l.proj w f := by
  obtain ⟨a,hg,t⟩ := h.orth
  have le : AddSubgroup.zmultiples u ≤ modes g := AddSubgroup.zmultiples_le.mpr (eigen_mem h.nz hg)
  obtain ⟨w,hw⟩ := l.partition g h.nz le
  refine ⟨w,?_⟩
  have h0 := l.eigen w g ⟨u,AddSubgroup.mem_zmultiples u⟩
  rw [hw] at h0
  have he := scalar_unique h.nz (h0.symm.trans hg)
  have h1 : ∀ x, shift u (l.proj w x)=a • l.proj w x := by
    intro x; rw [← he]; exact l.eigen w x ⟨u,AddSubgroup.mem_zmultiples u⟩
  have eq : ∀ v, bracket v (l.proj w f)=bracket v g := by
    intro v
    rw [l.on_left,← l.adjoint,t _ (h1 _),l.adjoint,hw]
    exact (by have e := l.on_left w v g; rw [hw] at e; exact e.symm)
  apply sub_eq_zero.mp
  apply (mass_zero _).mp
  apply Complex.ofReal_injective
  rw [← bracket_self,Complex.ofReal_zero]
  have sub (v : X → ℂ) : bracket v (g-l.proj w f)=0 := by
    rw [show bracket v (g-l.proj w f)=bracket v g-bracket v (l.proj w f) by
      simp [bracket,mul_sub,sum_sub_distrib],eq,sub_self]
  exact sub _

theorem Lift.outcome (l : Lift H) (w : Dual H) (h : l.proj w f ≠ 0)
    (v : H) (gen : AddSubgroup.zmultiples v.val = H) :
    Outcome v.val f (l.proj w f) := by
  refine ⟨h,l.phase w v,l.eigen w f v,?_⟩
  intro g e
  refine l.overlap w g f ?_
  intro t
  obtain ⟨b,hb,kb⟩ := agree_axis (l.eigen w f v) e t.val (by rw [gen];exact t.property)
  rw [← scalar_unique h (hb.symm.trans (l.eigen w f t))]; exact kb

theorem Terminal.outcome (h : Terminal f) (hp : (addOrderOf u).Prime) (e : Outcome u f g) :
    Ray g := by
  obtain ⟨l⟩ := has_lift (axis_iso u)
  obtain ⟨w,t⟩ := e.projected l
  rw [t]
  exact h _ (by rwa [Fintype.card_zmultiples]) _ _ (t ▸ e.nz)

theorem terminal_of_outcome (h : ∀ u : Label X, (addOrderOf u).Prime →
    ∀ g, Outcome u f g → Ray g) : Terminal f := by
  intro K hk l w ne
  letI : Nontrivial K := Fintype.one_lt_card_iff_nontrivial.mp hk.one_lt
  obtain ⟨u,hu⟩ := exists_ne (0:K)
  letI := Fact.mk hk
  have p := axis_size (show u.val≠0 from fun e => hu (Subtype.ext e))
    (show Fintype.card K • u.val=0 from congrArg Subtype.val
      (show Fintype.card K • u=0 from card_nsmul_eq_zero))
  have he := count_eq (AddSubgroup.zmultiples_le.mpr u.property) p.ge
  exact h u (by rw [← Fintype.card_zmultiples,p];exact hk) _ (l.outcome w ne u he)

end
end AbelPauli
#print axioms AbelPauli.Outcome.projected
#print axioms AbelPauli.terminal_of_outcome
