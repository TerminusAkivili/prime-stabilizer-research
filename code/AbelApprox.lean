import AbelAsymptotic
import AbelUniform
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
open Real Postselect
open Fidelity (joint power)
variable {L I : Type} [Fintype I] [Fintype L] {d n k p : ℕ} {a b γ : ℝ}

variable {V : I → Type} [∀ i,AddCommGroup (V i)] [∀ i,Fintype (V i)]

theorem Bound.fidelity (h : Bound f a) (v : X → ℂ) (hv : v≠0) :
    Weyl.fidelity f v ≤ (rank v:ℝ)*a :=
  (div_le_iff₀ ((mass_nonneg _).lt_of_ne (Ne.symm (mt (mass_zero _).mp hv)))).mpr
    (h.exact_rank v)

theorem Bound.near (h : Bound f (exp (-a))) (hf : mass f=1)
    {ε : ℝ} (hε : 0≤ε) (he : ε<1) (v : X → ℂ) (hv : distanceSq f v ≤ ε^2) :
    (1-ε^2)*exp a ≤ rank v := by
  have hp : 0 < mass v := by
    apply (mass_nonneg v).lt_of_ne
    intro e
    rw [(mass_zero _).mp e.symm,distanceSq,sub_zero,hf] at hv
    nlinarith
  have t := (sub_le_sub_left hv 1).trans (distance_bound f v hf hp _ (h.exact_rank v))
  rw [Real.exp_neg,← div_eq_mul_inv] at t
  exact (le_div_iff₀ (exp_pos _)).mp t

theorem Bound.approx (h : Bound f (exp (-a))) (hf : mass f=1)
    {ε : ℝ} (hε : 0≤ε) (he : ε<1) : (1-ε^2)*exp a ≤ approxRank ε f := by
  obtain ⟨v,hv,k⟩ := Nat.sInf_mem (s:={n : ℕ | ∃ v : X → ℂ, distanceSq f v ≤ ε^2 ∧ rank v=n})
    ⟨_,f,by simp [distanceSq,mass,sq_nonneg],rfl⟩
  exact (h.near hf hε he v hv).trans_eq (congrArg Nat.cast k)

def ProductEstimates (d : ℕ) (c : ℝ) :=
  ∀ (I : Type) [Fintype I] (V : I → Type) [∀ i,AddCommGroup (V i)] [∀ i,Fintype (V i)],
    (∀ i,∀ x:V i,d • x=0) → ∀ u : ∀ i,V i → ℂ, (∀ i,mass (u i)=1) →
    (∀ v : (∀ i,V i) → ℂ, v≠0 →
      Weyl.fidelity (joint u) v ≤ rank v * exp (-(c*∑ i,dist (u i)))) ∧
    (∀ ε : ℝ, 0≤ε → ε<1 →
      (∀ v : (∀ i,V i) → ℂ, distanceSq (joint u) v ≤ ε^2 →
        (1-ε^2)*exp (c*∑ i,dist (u i)) ≤ rank v) ∧
      (1-ε^2)*exp (c*∑ i,dist (u i)) ≤ approxRank ε (joint u))

/-- Composite Theorem 7.2. The quantifier over c precedes the block
index type, all system types, all unit targets, and the joint vector. -/
theorem approx_products (hd : 2≤d) (anchor : ApproxInput d) :
    ∃ c : ℝ, 0<c ∧ ProductEstimates d c := by
  obtain ⟨c,hc,e⟩ := uniform_conversion hd (discount_pos hd)
  refine ⟨c,hc,?_⟩
  intro I _ V _ _ h u hu
  have r : Bound (joint u) (exp (-(c*∑ i,dist (u i)))) := by
    apply (block_bound hd anchor u hu).mono
    rw [exp_le_exp,neg_le_neg_iff,mul_sum]
    exact sum_le_sum (fun i _ => e _ (h i) _ (hu i))
  have m : mass (joint u) = 1 := by rw [mass_joint];simp [hu]
  exact ⟨r.fidelity,fun _ hε he => ⟨r.near m hε he,r.approx m hε he⟩⟩

end
end AbelPauli
#print axioms AbelPauli.approx_products
