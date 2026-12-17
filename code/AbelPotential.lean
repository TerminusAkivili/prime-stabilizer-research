import AbelInstrument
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

variable {C : Code X → ℝ → Prop} {weight : ℝ}

theorem Barrier.run (h : Barrier ok f C) (r : Run p ok A a)
    (l : Live A) (u : C s weight) (m : s.supports A) (eq : checks A=s.group)
    (hc : 0<c) (d : Factor A s.proj c) : a f≤c*weight := by
  induction r generalizing s weight c with
  | quit => exact mul_nonneg hc.le (h.pos _ _ u)
  | accept A v =>
    dsimp only
    rw [s.factor _ d]
    exact mul_le_mul_of_nonneg_left (h.endgame s weight u A l v m eq) hc.le
  | @step Y Z I _ _ _ _ _ A F M v g ih =>
    let U := fun j => (F j).comp A
    obtain ⟨K,i,k,b⟩ := Regular.first l m d M.regular
    have e (j : I) (z : U j=0) : v j f=0 :=
      (g j).dark (show U j f=0 by rw [z];rfl)
    dsimp only
    rw [← sum_lit e]
    by_cases a : Fintype.card K * Fintype.card T≤Fintype.card X
    · exact b.charge hc.le k a h u i _ (fun j => (g j).nonneg _)
        fun j hj _ _ _ y z r q w => ih j (b.live j hj) y z r q w
    have zero (j : I) (hj : j ∈ lit U) : v j f=0 :=
      (g j).thin (b.live j hj).safe h.clear (by rw [b.check j hj]; exact lt_of_not_ge a) f
    rw [sum_eq_zero zero]
    exact mul_nonneg hc.le (h.pos _ _ u)

theorem Barrier.bound (h : Barrier ok f C) (r : Adaptive p ok a)
    (u : C s weight) (e : s.group=⊥) : a f≤weight := by
  obtain ⟨l,m,q,d⟩ := Code.start e
  simpa using h.run r l u m q one_pos d

end
end AbelPauli
#print axioms AbelPauli.Barrier.run
#print axioms AbelPauli.Barrier.bound
