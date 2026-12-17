import AbelFiber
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

omit [Fintype Y] [Fintype Z] in
theorem piece_plane (f : X → ℂ) (i j k : Y)
    (h : ∀ x, s x=i → A x=A z) (t : ∀ x,s x=j → A x=A z)
    (u : ∀ x, s x=k → A x=A z) (l : ∀ x, s x=i+j-k → A x=A z)
    (hj : prob s f j=prob s f i) (hk : prob s f k=prob s f i)
    {δ : ℝ} (d : 8*√(dist (pure (piece A z f))) ≤ δ) :
    planeTest (prob s f i) (portion A z f) (prob s f (i+j-k)) δ := by
  let v := pure (piece A z f)
  obtain ⟨g,hg,hu,e⟩ := (attained v).1
  let b := portion A z f
  let r := innerMap s A
  let P (i : Y) := prob r g (i-s z)
  have w (x : Y) (hx : ∀ y,s y=x → A y=A z) :
      |prob s f x-b*P x|≤δ*b/8 := by
    rw [piece_prob s A z f x hx]
    change |b*prob r v _ - b*prob r g _| ≤ _
    rw [← mul_sub,abs_mul,abs_of_nonneg (show 0≤b from mass_nonneg _),mul_comm δ,mul_div_assoc]
    have a := prob_err (show mass v=1 from pure_mass _) hu r (x-s z)
    rw [e] at a
    refine mul_le_mul_of_nonneg_left (a.trans ?_) (mass_nonneg _)
    change 8*√(dist v)≤δ at d
    change √(dist v)≤δ/8
    linarith
  refine ⟨Fin 3,inferInstance,![P i,P j,P k],P (i+j-k),?_,w _ l,?_⟩
  · intro a
    fin_cases a
    · exact w i h
    · exact hj ▸ w j t
    · exact hk ▸ w k u
  intro pos a
  have pi : 0 < P i := pos 0
  have pj : 0 < P j := pos 1
  have pk : 0 < P k := pos 2
  have pj' : P j=P i := hg.prob_flat r pj pi
  have pk' : P k=P i := hg.prob_flat r pk pi
  have pl : P (i+j-k)=P i := by
    unfold P
    rw [show i+j-k-s z=(i-s z)+(j-s z)-(k-s z) by abel]
    exact hg.prob_affine r pj pk
  rw [pl];fin_cases a
  · rfl
  · exact pj'
  exact pk'

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem piece_clip (f : X → ℂ) (m : X →+ Y)
    (h : A.ker ≤ m.ker) : piece A z (clip m (m z) f)=piece A z f := by
  funext x
  change (if m (z+x.val)=m z then f _ else 0) = f _
  rw [if_pos (by rw [map_add,show m x.val=0 from h x.property,add_zero])]

omit [Fintype Z] in
theorem piece_many (f : X → ℂ) (U : Finset Y)
    (h : ∀ i∈U, ∀ x, s x=i → A x=A z) :
    ∑ i∈U,prob s f i ≤ portion A z f := by
  have k : (∑ i∈U,prob s f i) =
      ∑ i∈U, prob (innerMap s A) (piece A z f) (i-s z) :=
    sum_congr rfl fun i hi => piece_entry _ _ _ _ _ (h i hi)
  rw [k]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ U)
    (f:=fun i => prob (innerMap s A) (piece A z f) (i-s z))
    (fun _ _ _ => mass_nonneg _)).trans_eq
    ((Equiv.sum_comp (Equiv.subRight (s z)) (prob (innerMap s A) (piece A z f))).trans
      (prob_total _ _))

end
end AbelPauli
#print axioms AbelPauli.piece_plane
#print axioms AbelPauli.piece_many
