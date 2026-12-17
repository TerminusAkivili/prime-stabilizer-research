import AbelPrimes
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

variable {U : Type} [AddCommGroup U] [Fintype U] {h : Y → ℂ} {u : Z → ℂ} {v : U → ℂ}

/-- For exact rank it is enough to exhibit a nonzero output via a
linear map that preserves the dictionary even with a spectator. -/
def Gives (f : X → ℂ) (g : Y → ℂ) := ∃ A : Op X Y, Safe A ∧ A f=g

theorem Gives.le (h : Gives f u) : rank u ≤ rank f := by
  obtain ⟨A,a,rfl⟩ := h
  exact a.rank_le _

theorem Gives.trans (t : Gives f h) (r : Gives h u) : Gives f u := by
  obtain ⟨A,a,rfl⟩ := t
  obtain ⟨B,b,rfl⟩ := r
  exact ⟨B.comp A,b.comp a,rfl⟩

theorem Gives.pull (e : Y →+ X) (k : ∀ y,f (e y)=h y) : Gives f h :=
  ⟨AbelPauli.pull e 0,pull_safe _ _,funext fun y => by
    change f (0+e y)=_; rw [zero_add,k]⟩

theorem Gives.swap (f : X → ℂ) (h : Y → ℂ) : Gives (pair f h) (pair h f) :=
  Gives.pull (AddEquiv.prodComm : Y × X ≃+ X × Y).toAddMonoidHom (fun _ => mul_comm _ _)

omit [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z] in
theorem side_pair (A : Op X Y) (f : X → ℂ) (g : Z → ℂ) :
    extendOp A (pair f g) = pair (A f) g := by
  funext ⟨x,y⟩
  change A (column (pair f g) y) x = _
  have k : column (pair f g) y=g y • f := funext (fun _ => mul_comm _ _)
  rw [k,map_smul];exact mul_comm _ _

theorem Gives.side (t : Gives f h) (u : Z → ℂ) : Gives (pair f u) (pair h u) := by
  obtain ⟨A,a,rfl⟩ := t
  exact ⟨extendOp A,a.extendOp,side_pair _ _ _⟩

theorem Gives.tensor (t : Gives f h) (k : Gives u v) : Gives (pair f u) (pair h v) :=
  (t.side u).trans ((Gives.swap _ _).trans ((k.side h).trans (Gives.swap _ _)))

theorem Gives.scalar (e : f ≠ 0) (h : Y → ℂ) (k : ∀ y,h y=1) : Gives f h := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp e
  change f x≠0 at hx
  refine ⟨(f x)⁻¹ • AbelPauli.pull (0 : Y →+ X) x,(pull_safe _ _).scale _,?_⟩
  funext y
  change (f x)⁻¹ * f (x+0) = _
  rw [add_zero,k,inv_mul_cancel₀ hx]

theorem Gives.as_one {f : X → ℂ} :
    Gives f (copies 1 f) := by
  refine Gives.pull (Pi.evalAddMonoidHom (fun _ : Fin 1 => X) 0) ?_
  intro y
  change f (y 0)=_
  simp [copies]

theorem Gives.append (n k : ℕ) (f : X → ℂ) :
    Gives (pair (copies n f) (copies k f)) (copies (n+k) f) := by
  let c : (Fin (n+k) → X) →+ (Fin n → X) × (Fin k → X) := {
    toFun x := (fun i => x (Fin.castAdd k i),fun i => x (Fin.natAdd n i))
    map_zero' := rfl
    map_add' _ _ := rfl }
  exact Gives.pull c (fun x => (Fin.prod_univ_add (fun i => f (x i))).symm)

end
end AbelPauli
#print axioms AbelPauli.Gives.tensor
#print axioms AbelPauli.Gives.append
