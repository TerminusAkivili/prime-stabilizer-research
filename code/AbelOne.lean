import AbelRoute
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

theorem Outcome.mass_le {u : Label X} (h : Outcome u f g) : mass g≤mass f := by
  obtain ⟨l⟩ := has_lift (axis_iso u)
  obtain ⟨w,e⟩ := h.projected l
  rw [e]
  exact (single_le_sum (f:=fun z => mass (l.proj z f)) (fun _ _ => mass_nonneg _)
    (mem_univ w)).trans_eq (l.total f)

theorem Route.mass_le {p : Nat.Primes} {A : (X → ℂ) →ₗ[ℂ] (ZMod p.val → ℂ)}
    (h : Route p A) (f : X → ℂ) : mass (A f) ≤ mass f := by
  induction h with
  | finish p e => exact ((Clifford.rename e).mass_eq _).le
  | next hp a x s ih =>
    exact (ih _).trans (by
      by_cases n : a.decode x f = 0
      · rw [(mass_zero _).mpr n];exact mass_nonneg _
      rw [← a.isometry x (a.decode x f)]
      exact (a.projected x n).mass_le)

omit [AddCommGroup X] in
theorem mass_pos (h : f≠0) : 0<mass f :=
  lt_of_le_of_ne (mass_nonneg _) (Ne.symm (mt (mass_zero _).mp h))

theorem one_copy_full (X : Type) [AddCommGroup X] [Fintype X] :
    ∃ M : Menu X, (∀ i, (M.prime i).val ∣ Fintype.card X ∧ Safe (M.branch i)) ∧
      ∀ f : X → ℂ, mass f=1 → ¬Ray f →
      ∃ i, 0 < mass (M.branch i f) ∧ mass (M.branch i f) ≤ 1 ∧ ¬Ray (M.branch i f) := by
  obtain ⟨M⟩ := one_copy X
  refine ⟨M,fun i => ⟨(M.path i).divisor,(M.path i).safe⟩,fun f e no => ?_⟩
  obtain ⟨i,ne,h⟩ := M.covers _ (nz e) no
  exact ⟨i,mass_pos ne,((M.path i).mass_le f).trans_eq e,h⟩

end
end AbelPauli
#print axioms AbelPauli.one_copy_full
