import AbelReward
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Real Filter Topology
variable {d : ℕ} {γ ε : ℝ}

theorem reward_rate (hg : 0<γ) (hf : mass f=1) {k : ℕ} (hk : 0<k) {q : ℝ}
    (t : Can d γ (copies k f) k (1-q)) : q/k ≤ rate d γ f := by
  have e := (add_one_le_exp _).trans (rate_upper hg hf hk t)
  rw [div_le_iff₀ (by exact_mod_cast hk : 0<(k:ℝ))]
  linarith

theorem Herald.gain (H : Herald d X) (hg : 0<γ) (ne : H.map≠0) :
    ∃ w : ℝ, 0<w ∧ ∀ f : X → ℂ, mass f=1 →
      w*mass (H.map (copies (unitsNeeded H.p) f)) ≤ rate d γ f := by
  obtain ⟨w,hw,k⟩ := Can.reward (d:=d) (γ:=γ) H.safe ne
  let n := unitsNeeded H.p
  have hn : 0<n := units_pos H.p
  have a := discount hg
  refine ⟨w*(1-exp (-γ))/n,by positivity,fun f hf => ?_⟩
  let v := H.map (copies n f)
  have t : Can d γ v n (mass v-mass v*(1-exp (-γ))) := by
    obtain ⟨c,e⟩ := H.correct f
    change v=c • _ at e
    rw [e,mass_scale,Planar.unit_cubic,mul_one,
      show ‖c‖^2-‖c‖^2*(1-exp (-γ))=‖c‖^2*exp (-γ) by ring]
    exact ((Can.unit H.p H.divisor).scale c).raise hn
  have s := k _ _ _ t
  rw [mass_copies,hf,one_pow] at s
  rw [div_mul_eq_mul_div,mul_assoc,mul_comm (1-exp (-γ))]
  exact reward_rate hg hf hn s

theorem compact_away (X : Type) [Fintype X] [AddCommGroup X] (ε : ℝ) :
    IsCompact {f : X → ℂ | mass f=1 ∧ ε≤dist f} := by
  let Q (g : X → ℂ) := {f : X → ℂ | ‖bracket f g‖^2≤1-ε}
  have hc (g : X → ℂ) : IsClosed (Q g) := by
    apply isClosed_le _ continuous_const
    unfold bracket;fun_prop
  have e : {f : X → ℂ | mass f=1 ∧ ε≤dist f} =
      {f | mass f=1} ∩ ⋂ g, ⋂ (_ : Ray g), ⋂ (_ : mass g=1), Q g := by
    ext f
    simp only [Q,Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_iInter]
    apply and_congr_right
    intro _
    unfold dist
    constructor
    · intro h g hg hu
      have k := best_bound f hg
      rw [hu,mul_one] at k;linarith
    intro h
    obtain ⟨g,hg,hu,i⟩ := (attained f).1
    linarith [h g hg hu]
  rw [e]
  exact (Weyl.compact_unit X).inter_right
    (isClosed_iInter (fun g => isClosed_iInter (fun _ => isClosed_iInter (fun _ => hc g))))

theorem fixed_dimension (e : ∀ x : X, d • x=0) (hg : 0<γ) (he : 0<ε) :
    ∃ c : ℝ,0<c ∧ ∀ f : X → ℂ,mass f=1 → ε≤dist f → c≤rate d γ f := by
  let P (S : Set (X → ℂ)) := ∃ a : ℝ,0<a ∧ ∀ f∈S,mass f=1 → a≤rate d γ f
  suffices P {f : X → ℂ | mass f=1 ∧ ε≤dist f} by
    obtain ⟨a,h,k⟩ := this
    exact ⟨a,h,fun f h t => k f ⟨h,t⟩ h⟩
  apply (compact_away X ε).induction_on (p:=P)
  · exact ⟨1,one_pos,by simp⟩
  · rintro _ _ h ⟨a,ha,k⟩
    exact ⟨a,ha,fun f hf => k f (h hf)⟩
  · rintro _ _ ⟨a,ha,k⟩ ⟨b,hb,l⟩
    refine ⟨min a b,lt_min ha hb,?_⟩
    rintro f (t|t) u
    · exact (min_le_left _ _).trans (k f t u)
    · exact (min_le_right _ _).trans (l f t u)
  rintro f ⟨hf,k⟩
  have no : ¬Ray f := fun r => he.not_ge (k.trans_eq ((ray_iff hf).mpr r))
  obtain ⟨H,ne⟩ := has_herald e (nz hf) no
  obtain ⟨w,hw,t⟩ := H.gain hg (fun z => ne (by rw [z];rfl))
  let q (g : X → ℂ) := w*mass (H.map (copies (unitsNeeded H.p) g))
  have cont : Continuous q := by
    apply continuous_const.mul
    exact (Weyl.continuous_mass _).comp
      (H.map.continuous_of_finiteDimensional.comp (by unfold copies;fun_prop))
  have a : 0<q f := mul_pos hw (mass_pos ne)
  refine ⟨{g | q f/2 < q g},mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_const cont).mem_nhds (half_lt_self a)),q f/2,half_pos a,?_⟩
  exact fun g h u => (show q f/2<q g from h).le.trans (t g u)

end
end AbelPauli
#print axioms AbelPauli.fixed_dimension
