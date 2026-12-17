import AbelSlice
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Real Sector
variable (s : X →+ Y) (A : X →+ Z) (z : X)

def innerMap := s.comp A.ker.subtype

omit [Fintype Z] [Fintype Y] in
theorem piece_entry (f : X → ℂ) (i : Y) (h : ∀ x, s x=i → A x=A z) :
    prob s f i = prob (innerMap s A) (piece A z f) (i-s z) := by
  have t : push A.ker.subtype z (clip (innerMap s A) (i-s z) (piece A z f)) = clip s i f := by
    funext x
    by_cases e : A x=A z
    · let y : A.ker := ⟨x-z,by rw [AddMonoidHom.mem_ker,map_sub,e,sub_self]⟩
      have k : x=z+y.val := by change x=z+(x-z);abel
      have m : innerMap s A y=i-s z ↔ s x=i := by
        change s (x-z)=i-s z ↔ _
        rw [map_sub,sub_left_inj]
      have w := push_at A.ker.subtype z Subtype.val_injective
        (clip (innerMap s A) (i-s z) (piece A z f)) y
      rw [show z+A.ker.subtype y=x from k.symm] at w
      rw [w]
      change (if innerMap s A y=i-s z then f (z+y.val) else 0) = if s x=i then f x else 0
      rw [k.symm];simp only [m]
    have l : ¬∃ y : A.ker, x=z+A.ker.subtype y := by
      rintro ⟨y,rfl⟩
      exact e (by rw [map_add,show A (A.ker.subtype y)=0 from y.property,add_zero])
    rw [push_off _ _ _ _ l]
    exact (if_neg (mt (h x) e)).symm
  rw [prob,prob,← t,push_mass _ _ Subtype.val_injective]

omit [Fintype Z] [Fintype Y] in
theorem piece_prob (f : X → ℂ) (i : Y) (h : ∀ x, s x=i → A x=A z) :
    prob s f i = portion A z f * prob (innerMap s A) (pure (piece A z f)) (i-s z) := by
  rw [piece_entry s A z _ _ h]
  conv_lhs => arg 2;rw [← pure_same (piece A z f)]
  rw [prob_scale,Weyl.amp_sq];rfl

omit [Fintype Z] in
theorem piece_le (f : X → ℂ) (i : Y) (h : ∀ x, s x=i → A x=A z) :
    prob s f i ≤ portion A z f := by
  rw [piece_prob s A z _ _ h]
  exact mul_le_of_le_one_right (mass_nonneg _) (prob_le_one _ (pure_mass _) _)

omit [Fintype Y] in
theorem piece_line (hf : mass f=1) (i j : Y) (h : ∀ x, s x=i → A x=A z)
    (k : ∀ x, s x=j → A x=A z) {δ : ℝ} (d : 4*√(dist (pure (piece A z f))) ≤ δ) :
    lineTest (prob s f i) (prob s f j) δ := by
  let v := pure (piece A z f)
  obtain ⟨g,hg,hu,e⟩ := (attained v).1
  let b := portion A z f
  let l := innerMap s A
  have w (x : Y) (hx : ∀ y,s y=x → A y=A z) :
      |prob s f x-b*prob l g (x-s z)|≤δ/4 := by
    rw [piece_prob s A z f x hx]
    change |b*prob l v _ - b*prob l g _| ≤ _
    rw [← mul_sub,abs_mul,abs_of_nonneg (show 0≤b from mass_nonneg _)]
    have t := prob_err (show mass v=1 from pure_mass _) hu l (x-s z)
    rw [e] at t
    exact (mul_le_of_le_one_left (abs_nonneg _) (portion_le A z hf)).trans
      (t.trans (by change √(dist v)≤δ/4; change 4*√(dist v)≤δ at d;linarith))
  refine ⟨_,_,w i h,w j k,fun hi hj => ?_⟩
  have nb : 0≤b := mass_nonneg _
  rw [hg.prob_flat l (pos_of_mul_pos_right hi nb) (pos_of_mul_pos_right hj nb)]

end
end AbelPauli
#print axioms AbelPauli.piece_prob
#print axioms AbelPauli.piece_line
