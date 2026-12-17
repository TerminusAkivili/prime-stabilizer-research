import GeoPerimeter
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

/-- A finite tensor format. A product groups its legs by location.
The final constructor allows varying positions over a finite index. -/
inductive Board : Type → Type 1
  | node {X : Type} (p : Point) : Board X
  | join {X Y : Type} (P : Board X) (Q : Board Y) : Board (X × Y)
  | each {I X : Type} [Fintype I] (P : I → Board X) : Board (I → X)

namespace Board
variable {X Y Z I : Type}

def sites : {X : Type} → Board X → Finset Point
  | _,node p => {p}
  | _,join P Q => P.sites ∪ Q.sites
  | _,each P => univ.biUnion (fun i => (P i).sites)

/-- Equality of the entire tuple at a single location. -/
def agree : {X : Type} → Board X → Point → X → X → Prop
  | _,node p,z,x,y => p=z → x=y
  | _,join P Q,z,x,y => P.agree z x.1 y.1 ∧ Q.agree z x.2 y.2
  | _,each P,z,x,y => ∀ i, (P i).agree z (x i) (y i)

theorem equiv (P : Board X) (z : Point) : Equivalence (P.agree z) := by
  induction P with
  | node p =>
    simp only [agree]
    exact ⟨fun _ _ => rfl,fun h e => (h e).symm,fun h h' e => (h e).trans (h' e)⟩
  | join P Q h k =>
    simp only [agree]
    exact ⟨fun x => ⟨h.refl _,k.refl _⟩,fun l => ⟨h.symm l.1,k.symm l.2⟩,
      fun l m => ⟨h.trans l.1 m.1,k.trans l.2 m.2⟩⟩
  | each P h =>
    simp only [agree]
    exact ⟨fun x i => (h i).refl _,fun l i => (h i).symm (l i),
      fun l m i => (h i).trans (l i) (m i)⟩

theorem separate (P : Board X) {x y : X} (h : ∀ z ∈ P.sites, P.agree z x y) : x=y := by
  induction P with
  | node p => exact h p (by simp [sites]) rfl
  | join P Q h₁ h₂ =>
    exact Prod.ext (h₁ fun z hz => (h z (by simp [sites,hz])).1)
      (h₂ fun z hz => (h z (by simp [sites,hz])).2)
  | each P ih =>
    funext i
    apply ih i
    intro z hz
    exact h z (mem_biUnion.mpr ⟨i,mem_univ _,hz⟩) i

def Follows (P : Board X) (Q : Board Y) (u : Y → X) :=
  ∀ z y y', Q.agree z y y' → P.agree z (u y) (u y')

/-- Exactly products of coefficient arrays, each depending only on
the old and new local indices of its own site. Repeating a site
multiplies its two entries, still giving one matrix for that site. -/
inductive Local (P : Board X) (Q : Board Y) : (X → Y → ℂ) → Prop
  | atPoint (z : Point) {k : X → Y → ℂ}
    (h : ∀ x x' y y', P.agree z x x' → Q.agree z y y' → k x y = k x' y') : Local P Q k
  | mul {k l : X → Y → ℂ} (h : Local P Q k) (h' : Local P Q l) :
      Local P Q (fun x y => k x y*l x y)

variable {P : Board X} {Q : Board Y}

theorem Local.constant (c : ℂ) : Local P Q (fun _ _ => c) :=
  .atPoint 0 (fun _ _ _ _ _ _ => rfl)

theorem Local.product (s : Finset I) (k : I → X → Y → ℂ) (h : ∀ i, P.Local Q (k i)) :
    P.Local Q (fun x y => ∏ i ∈ s, k i x y) := by
  induction s using Finset.induction_on with
  | empty => simpa using (constant (P:=P) (Q:=Q) 1)
  | @insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a).mul ih

theorem Follows.select {u : Y → X} (h : P.Follows Q u) :
    P.Local Q (fun x y => if x=u y then 1 else 0) := by
  let k (z : Point) (x : X) (y : Y) : ℂ := if P.agree z x (u y) then 1 else 0
  have e : (fun x y => if x=u y then (1:ℂ) else 0) =
      (fun x y => ∏ z ∈ P.sites, k z x y) := by
    funext x y
    split_ifs with hx
    · subst x
      exact (prod_eq_one fun z _ => if_pos ((P.equiv z).refl _)).symm
    · have m : ∃ z ∈ P.sites, ¬P.agree z x (u y) := by
        by_contra! hf
        exact hx (P.separate hf)
      obtain ⟨z,hz,h'⟩ := m
      exact (prod_eq_zero hz (show k z x y = 0 from if_neg h')).symm
  rw [e]
  apply Local.product
  intro z
  apply Local.atPoint z
  intro x x' y y' hx hy
  have l := P.equiv z
  have m := h z _ _ hy
  have a : P.agree z x (u y) ↔ P.agree z x' (u y') :=
    ⟨fun v => l.trans (l.symm hx) (l.trans v m),
     fun v => l.trans hx (l.trans v (l.symm m))⟩
  simp only [k,a]

end Board

end
end Planar.Geometry
#print axioms Planar.Geometry.Board.Follows.select
