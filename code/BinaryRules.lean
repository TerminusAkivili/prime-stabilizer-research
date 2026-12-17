import BinaryTriangle
import AbelMirror
open Finset RankTransfer AbelPauli ComplexConjugate
open scoped Classical BigOperators
namespace Binary
noncomputable section
local notation "B" => ZMod 2
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod 2) ℂ)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z] {f g : X → ℂ}

def Stab (f : X → ℂ) := f∈dict X

namespace Stab

theorem safe (h : Stab f) {A : Op X Y} (e : Safe A) : Stab (A f) := by
  rcases h with rfl|h
  · exact Or.inl (map_zero A)
  exact or_iff_not_imp_left.mpr (e.on_vec h)

theorem scale (h : Stab f) (c : ℂ) : Stab (c • f) := by
  rcases h with rfl|h
  · exact Or.inl (smul_zero _)
  by_cases e : c=0
  · exact Or.inl (by rw [e,zero_smul])
  exact Or.inr (h.scale e)

theorem const (c : ℂ) : Stab (fun _ : X => c) := by
  have g : Stab (fun _ : X => 1) := Or.inr (ray_char 0)
  rw [show (fun _ : X => c)=c • (fun _ : X => 1) by ext;simp]
  exact g.scale c

theorem pull (h : Stab f) {a : Y → X} (e : Gauss.Aff a) :
    Stab (fun y => f (a y)) := by
  let m : Y →+ X := {
    toFun y := a y-a 0
    map_zero' := sub_self _
    map_add' x y := by rw [e];abel }
  have k : (fun y => f (a y))=AbelPauli.pull m (a 0) f := by
    funext y
    change f (a y)=f (a 0+(a y-a 0))
    rw [add_sub_cancel]
  rw [k]
  exact h.safe (pull_safe _ _)

theorem mul (h : Stab f) (k : Stab g) : Stab (fun x => f x*g x) := by
  rcases h with rfl|h
  · exact Or.inl (funext fun x => zero_mul _)
  exact k.safe (safe_diag h)

theorem prod {I : Type} (s : Finset I) {f : X → I → ℂ}
    (h : ∀ i∈s, Stab (fun x => f x i)) : Stab (fun x => ∏ i∈s,f x i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const (X:=X) 1)
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem marginal {F : X×Y → ℂ} (h : Stab F) : Stab (fun x => ∑ y,F (x,y)) := by
  rcases h with rfl|h
  · exact Or.inl (by ext;simp)
  exact (show Stab _ from Or.inr h.swap).safe (safe_sum _ _)

theorem starred (h : Stab f) : Stab (fun x => conj (f x)) := by
  rcases h with rfl|h
  · exact Or.inl (by ext;simp)
  have z : bar f≠0 := fun e => h.1 (by rw [← bar_bar f,e];ext;simp [bar])
  apply Or.inr
  apply ray_of_size z
  have e (t : modes f) : mirror X t.val∈modes (bar f) := by
    obtain ⟨a,_,q⟩ := t.prop
    exact eigen_mem z (by rw [← bar_shift,q,bar_scale])
  rw [← h.size]
  exact Fintype.card_le_of_injective (fun t => ⟨_,e t⟩)
    fun _ _ g => Subtype.ext ((mirror X).injective (congrArg Subtype.val g))

end Stab

end
end Binary
#print axioms Binary.Stab.const
#print axioms Binary.Stab.pull
#print axioms Binary.Stab.prod
#print axioms Binary.Stab.marginal
#print axioms Binary.Stab.starred
