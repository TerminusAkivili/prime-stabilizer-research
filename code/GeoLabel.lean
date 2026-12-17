import GeoOrdinary
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

open Board
variable {X Y Z U : Type}

def duo (a b : Point) : Board (X × Y) := Board.join (node a) (node b)
def trio (a b c : Point) : Board (X × Y × Z) := Board.join (node a) (duo b c)
def quad (a b c d : Point) : Board (X × Y × Z × U) := Board.join (node a) (trio b c d)

def link (X : Type) (x : X × X) : ℂ := if x.1=x.2 then 1 else 0
def shared (X : Type) (x : X × X × X) : ℂ := if x.1=x.2.1 ∧ x.1=x.2.2 then 1 else 0

namespace Ordinary
variable (S : Ordinary) (a b c : Point) (I : Type) [Fintype I] [Nonempty I]

theorem wire : S.val (duo a b) (link I) = exp (dist2 a b * dim I) := by
  let q : Fin 2 → Point := ![a,b]
  let P := each (fun i => (node (q i) : Board I))
  let u (x : I × I) := ![x.1,x.2]
  let v (x : Fin 2 → I) := (x 0,x 1)
  have f : P.Follows (duo a b) u := by
    intro z x y h i
    fin_cases i
    · exact h.1
    · exact h.2
  have g : (duo a b).Follows P v := fun _ _ _ h => ⟨h 0,h 1⟩
  have e : Function.RightInverse v u := by
    intro x
    funext i
    fin_cases i <;> rfl
  have k : link I = fun y => diagonal _ _ (u y) := by
    funext y
    simp [diagonal,link,Fin.forall_fin_two,u,eq_comm]
  have hs : univ.image q = {a,b} := by
    ext p
    simp [mem_image,Fin.exists_fin_two,q,eq_comm]
  rw [k,S.relabel _ f g e,S.label q I,hs,width_pair]

theorem triple : S.val (trio a b c) (shared I) =
    exp ((dist2 a b + dist2 b c + dist2 c a)/2 * dim I) := by
  let q : Fin 3 → Point := ![a,b,c]
  let P := each (fun i => (node (q i) : Board I))
  let u (x : I × I × I) := ![x.1,x.2.1,x.2.2]
  let v (x : Fin 3 → I) := (x 0,x 1,x 2)
  have f : P.Follows (trio a b c) u := by
    intro z x y h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have g : (trio a b c).Follows P v := fun _ _ _ h => ⟨h 0,h 1,h 2⟩
  have e : Function.RightInverse v u := by
    intro x
    funext i
    fin_cases i <;> rfl
  have k : shared I = fun y => diagonal _ _ (u y) := by
    funext y
    simp only [diagonal,shared]
    have hk : (∀ i j, u y i = u y j) ↔ y.1=y.2.1 ∧ y.1=y.2.2 := by
      refine ⟨fun h => ⟨h 0 1,h 0 2⟩,?_⟩
      intro h i j
      fin_cases i <;> fin_cases j <;> simp [u,← h.1,← h.2]
    simp only [hk]
  have hs : univ.image q = {a,b,c} := by
    ext p
    rw [mem_image]
    simp only [mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [q]
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  rw [k,S.relabel _ f g e,S.label q I,hs,width_triangle]

end Ordinary

end
end Planar.Geometry
#print axioms Planar.Geometry.Ordinary.wire
#print axioms Planar.Geometry.Ordinary.triple
