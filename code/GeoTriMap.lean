import GeoLabel
import TriChart
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

open Board
namespace Ordinary
variable (S : Ordinary) {I X Y Z E F G : Type} [Fintype I] [Fintype X] [Fintype Y]
  [Fintype Z] [Fintype E] [Fintype F] [Fintype G] (a b c : Point)

theorem rows3 (T : Tri X Y Z) (l : E → X) (m : F → Y) (n : G → Z)
    (f : E → ℂ) (g : F → ℂ) (h : G → ℂ) :
    S.val (trio a b c) (picked T l m n f g h) ≤ S.val (trio a b c) T := by
  let P : Board (X × Y × Z) := trio a b c
  let Q : Board (E × F × G) := trio a b c
  let u (x : E × F × G) := (l x.1,m x.2.1,n x.2.2)
  have hf : P.Follows Q u := fun _ _ _ k =>
    ⟨fun e => congrArg l (k.1 e),fun e => congrArg m (k.2.1 e),fun e => congrArg n (k.2.2 e)⟩
  have ha : P.Local Q (fun _ y => f y.1) :=
    .atPoint a fun _ _ _ _ _ k => congrArg f (k.1 rfl)
  have hb : P.Local Q (fun _ y => g y.2.1) :=
    .atPoint b fun _ _ _ _ _ k => congrArg g (k.2.1 rfl)
  have hc : P.Local Q (fun _ y => h y.2.2) :=
    .atPoint c fun _ _ _ _ _ k => congrArg h (k.2.2 rfl)
  exact S.pull T u (fun y => f y.1*g y.2.1*h y.2.2) hf ((ha.mul hb).mul hc)

theorem triMap (l : I → X) (m : I → Y) (n : I → Z)
    (f : X → E → ℂ) (g : Y → F → ℂ) (h : Z → G → ℂ) :
    S.val (trio a b c) (spread (f ∘ l) (g ∘ m) (h ∘ n)) ≤
      S.val (trio a b c) (emit l m n) := by
  let P : Board (X × Y × Z) := trio a b c
  let Q : Board (E × F × G) := trio a b c
  have ha : P.Local Q (fun x y => f x.1 y.1) :=
    .atPoint a fun _ _ _ _ k t => congrArg₂ f (k.1 rfl) (t.1 rfl)
  have hb : P.Local Q (fun x y => g x.2.1 y.2.1) :=
    .atPoint b fun _ _ _ _ k t => congrArg₂ g (k.2.1 rfl) (t.2.1 rfl)
  have hc : P.Local Q (fun x y => h x.2.2 y.2.2) :=
    .atPoint c fun _ _ _ _ k t => congrArg₂ h (k.2.2 rfl) (t.2.2 rfl)
  refine le_trans (le_of_eq ?_) (S.restrict P Q _ _ ((ha.mul hb).mul hc))
  congr 1
  funext y
  simp only [emit,spread,Function.comp_apply,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [unitEntry,Fintype.sum_prod_type,mul_ite]

theorem tensor3 (T : Tri X Y Z) (V : Tri E F G) :
    S.val (trio a b c) (times3 T V) = S.val (trio a b c) T * S.val (trio a b c) V := by
  let u (x : (X × E) × (Y × F) × Z × G) :=
    ((x.1.1,x.2.1.1,x.2.2.1),x.1.2,x.2.1.2,x.2.2.2)
  let v (x : (X × Y × Z) × E × F × G) :=
    ((x.1.1,x.2.1),(x.1.2.1,x.2.2.1),(x.1.2.2,x.2.2.2))
  have f : ((trio a b c).join (trio a b c)).Follows (trio a b c) u := by
    intro z x y h
    simp only [Board.agree,trio,duo,u]
    exact ⟨⟨fun e => congrArg Prod.fst (h.1 e),fun e => congrArg Prod.fst (h.2.1 e),
      fun e => congrArg Prod.fst (h.2.2 e)⟩,fun e => congrArg Prod.snd (h.1 e),
      fun e => congrArg Prod.snd (h.2.1 e),fun e => congrArg Prod.snd (h.2.2 e)⟩
  have g : (trio a b c).Follows ((trio a b c).join (trio a b c)) v :=
    fun _ _ _ h => ⟨fun e => Prod.ext (h.1.1 e) (h.2.1 e),
      fun e => Prod.ext (h.1.2.1 e) (h.2.2.1 e),fun e => Prod.ext (h.1.2.2 e) (h.2.2.2 e)⟩
  rw [← S.tensor]
  exact S.relabel (external T V) f g (fun _ => rfl)

end Ordinary

end
end Planar.Geometry
#print axioms Planar.Geometry.Ordinary.triMap
#print axioms Planar.Geometry.Ordinary.tensor3
