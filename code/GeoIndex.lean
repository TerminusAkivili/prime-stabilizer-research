import GeoOrdinary
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

open Board
namespace Ordinary
variable (S : Ordinary) {X : Type} [Fintype X] (P : Board X)

/-- Finite multiplicativity, including the empty tensor. -/
theorem indexed {I : Type} [Fintype I] [DecidableEq I] (f : I → X → ℂ) :
    S.val (.each fun _ : I => P) (fun x => ∏ i, f i (x i)) = ∏ i, S.val P (f i) := by
  revert f
  rename_i hI dI
  revert dI
  refine Fintype.induction_empty_option (P:=fun I [Fintype I] => ∀ [DecidableEq I] (f : I → X → ℂ),
    S.val (.each fun _ : I => P) (fun x => ∏ i, f i (x i)) = ∏ i, S.val P (f i)) ?_ ?_ ?_ I
  · intro I J _ e ih _ f
    letI := Fintype.ofEquiv J e.symm
    let u (x : J → X) : I → X := fun i => x (e i)
    let v (x : I → X) : J → X := fun i => x (e.symm i)
    have a : (each fun _ : I => P).Follows (each fun _ : J => P) u :=
      fun _ _ _ h i => h (e i)
    have b : (each fun _ : J => P).Follows (each fun _ : I => P) v :=
      fun _ _ _ h i => h (e.symm i)
    have c : Function.RightInverse v u := by intro x; funext i; simp [v,u]
    have eq (x : J → X) : (∏ j, f j (x j)) = ∏ i, f (e i) ((u x) i) :=
      (e.prod_comp (fun j => f j (x j))).symm
    simp only [eq]
    rw [S.relabel (fun y => ∏ i, f (e i) (y i)) a b c,ih (fun i => f (e i))]
    exact e.prod_comp (fun j => S.val P (f j))
  · intro _ f
    let u (_ : PEmpty → X) := ()
    let v (_ : Unit) : PEmpty → X := PEmpty.elim
    have a : (node 0).Follows (each fun _ : PEmpty => P) u :=
      fun _ _ _ _ _ => rfl
    have b : (each fun _ : PEmpty => P).Follows (node 0) v :=
      fun _ _ _ _ i => PEmpty.elim i
    have c : Function.RightInverse v u := fun _ => rfl
    simp only [Fintype.prod_empty]
    exact (S.relabel (fun _ => 1) a b c).trans (S.simple _ _ (by intro h; simpa using congrFun h ()))
  · intro I _ ih _ f
    let u (x : Option I → X) := (x none,fun i => x (some i))
    let v (x : X × (I → X)) (i : Option I) := i.elim x.1 x.2
    have a : (P.join (each fun _ : I => P)).Follows (each fun _ : Option I => P) u :=
      fun _ _ _ h => ⟨h none,fun i => h (some i)⟩
    have b : (each fun _ : Option I => P).Follows (P.join (each fun _ : I => P)) v := by
      intro z x y h i
      cases i with
      | none => exact h.1
      | some i => exact h.2 i
    have c : Function.RightInverse v u := fun _ => rfl
    simp only [Fintype.prod_option]
    have r := S.relabel (external (f none) (fun x : I → X => ∏ i, f (some i) (x i))) a b c
    rw [S.tensor,ih (fun i => f (some i))] at r
    exact r

end Ordinary

end
end Planar.Geometry
#print axioms Planar.Geometry.Ordinary.indexed
