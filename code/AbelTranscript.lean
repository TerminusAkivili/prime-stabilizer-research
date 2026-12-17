import AbelBranch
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

/-- The accepted records with their actual linear maps. Dependent
sums allow a different number of accepted records after each answer. -/
inductive Transcript (p : ℕ) {X T : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup T] [Fintype T] :
    {Y : Type} → [AddCommGroup Y] → [Fintype Y] → Op X Y →
    {I : Type} → [Fintype I] → (I → Op X T) → Prop
  | abort {Y : Type} [AddCommGroup Y] [Fintype Y] (A : Op X Y) :
      Transcript p A (fun i : Empty => (i.elim : Op X T))
  | done (A : Op X T) : Transcript p A (fun _ : Unit => A)
  | next {Y Z J : Type} [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z] [Fintype J]
      {I : J → Type} [∀ j,Fintype (I j)] (A : Op X Y)
      {F : J → Op Y Z} (m : Schedule p F) {G : ∀ j, I j → Op X T}
      (h : ∀ j,Transcript p ((F j).comp A) (G j)) :
      Transcript p A (fun u : Σ j,I j => G u.1 u.2)

theorem Run.records (h : Run p ok A a) : ∃ (I : Type) (_ : Fintype I) (G : I → Op X T),
    Transcript p A G ∧ (∀ i,ok (G i)) ∧ ∀ f, ∑ i,mass (G i f)=a f := by
  induction h with
  | quit A => exact ⟨_,_,_,.abort A,fun i => i.elim,by simp⟩
  | accept A k => exact ⟨_,_,_,.done A,fun _ => k,by simp⟩
  | @step _ _ J _ _ _ _ _ A F m v k ih =>
    choose I d G r t e using ih
    letI : ∀ j,Fintype (I j) := d
    refine ⟨_,_,_,.next A m r,fun u => t _ _,fun f => ?_⟩
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun j _ => e j f

theorem Transcript.run {I : Type} [Fintype I] {G : I → Op X T}
    (h : Transcript p A G) (e : ∀ i,ok (G i)) :
    Run p ok A (fun f => ∑ i,mass (G i f)) := by
  induction h with
  | abort A => simp;exact .quit A
  | done A => simp;exact .accept _ (e ())
  | next A m k ih =>
    simp only [Fintype.sum_sigma]
    exact .step _ m fun j => ih j (fun i => e ⟨j,i⟩)

end
end AbelPauli
#print axioms AbelPauli.Run.records
#print axioms AbelPauli.Transcript.run
