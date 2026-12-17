import AbelEnsemble
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
variable {A : Op X Y} {B : Op Y Z} {u a : Label X} {v b : Label Y} {w : Label Z}

variable {T : Type} [AddCommGroup T] [Fintype T] {J : Type} [Fintype J]
    {p : ℕ} {ok : Op X T → Prop} {a : (X → ℂ) → ℝ}

variable {I : Type} [Fintype I] {s : Code X} {t : I → Code X} {F : J → Op X Y}
    {K : AddSubgroup (Label X)} {D : Finset J} {c : ℝ}

/-- The bound at a signed check group may be certified by *any*
complete set of children within the next common unsigned group. -/
def Divide (C : Code X → ℝ → Prop) (s : Code X) (w : ℝ) (K : AddSubgroup (Label X)) :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Code X) (v : I → ℝ),
    resolves s t ∧ (∀ i,s.supports (t i).proj) ∧
    (∀ i,s.group<(t i).group ∧ (t i).group≤K ∧ C (t i) (v i)) ∧ ∑ i,v i≤w

structure Barrier (ok : Op X T → Prop) (f : X → ℂ) (C : Code X → ℝ → Prop) : Prop where
  clear : Unlocked ok
  pos : ∀ s w,C s w → 0≤w
  endgame : ∀ s w,C s w → ∀ A,Live A → ok A → s.supports A → checks A=s.group →
    mass (s.proj f)≤w
  step : ∀ s w,C s w → ∀ K : AddSubgroup (Label X),K ≤ perp K →
    Fintype.card K * Fintype.card T≤Fintype.card X → s.group<K → Divide C s w K

variable {C : Code X → ℝ → Prop} {w' : ℝ}

theorem count_strict {H K : AddSubgroup X} (e : H<K) : Fintype.card H<Fintype.card K :=
  lt_of_not_ge fun h => e.ne (count_eq e.le h)

omit [Fintype J] in
theorem Ensemble.charge {s : Code X} {D : Finset J} {w' : ℝ} (b : Ensemble s F D K c) (hc : 0≤c)
    (k : K ≤ perp K) (z : Fintype.card K * Fintype.card T≤Fintype.card X)
    (h : Barrier ok f C) (u : C s w') (a : s.group≤K) (v : J → ℝ)
    (nv : ∀ j,0≤v j)
    (e : ∀ j ∈ D,∀ (t : Code X) (w d : ℝ),C t w → t.supports (F j) →
      checks (F j)=t.group → 0<d → Factor (F j) t.proj d → v j≤d*w) :
    ∑ j ∈ D,v j ≤ c*w' := by
  by_cases eq : K=s.group
  · obtain ⟨r,g,tot⟩ := b.coeff eq
    rw [← tot,sum_mul]
    exact sum_le_sum fun j hj => e j hj s w' _ u (b.test j hj) ((b.check j hj).trans eq)
      (g j hj).1 (g j hj).2
  obtain ⟨L,y,t,z',ht,hs,hk,hc'⟩ := h.step s w' u K k z (lt_of_le_of_ne a (Ne.symm eq))
  apply le_trans (b.split_le ht (fun i => (hk i).2.1) v (fun j _ => nv j))
  apply le_trans _ (mul_le_mul_of_nonneg_left hc' hc)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  exact (b.restrict (t i) (hs i) (hk i).2.1).charge hc k z h (hk i).2.2 (hk i).2.1 v nv
    (fun j hj => e j ((selected_iff _).mp hj).1)
termination_by Fintype.card K-Fintype.card s.group
decreasing_by
  have d := count_strict (hk i).1
  have a := count_le (hk i).2.1
  omega

end
end AbelPauli
#print axioms AbelPauli.Ensemble.charge
