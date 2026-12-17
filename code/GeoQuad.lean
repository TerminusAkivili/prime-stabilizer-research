import GeoIndex
import GeoLabel
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

open Board
variable {X Y Z U E F G H I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]
  [Fintype E] [Fintype F] [Fintype G] [Fintype H]

def flatten (T : Four X Y Z U) (v : X × Y × Z × U) :=
  T v.1 v.2.1 v.2.2.1 v.2.2.2

theorem scaleExp {η w : ℝ} (he : 0 < η) (hw : 0 < w) (r : ℝ) :
    (exp (η*r)) ^ (1/(η*w)) = exp (r/w) := by
  rw [← exp_mul]
  congr 1
  field_simp

theorem scaleLe {η w x r : ℝ} (he : 0 < η) (hw : 0 < w) (hx : 0 ≤ x) :
    x ^ (1/(η*w)) ≤ exp (r/w) ↔ x ≤ exp (η*r) := by
  rw [← scaleExp he hw r,rpow_le_rpow_iff hx (exp_pos _).le (by positivity)]

namespace Ordinary
variable (S : Ordinary) (a b c d : Point)

theorem tensor4 (T : Four X Y Z U) (V : Four E F G H) :
    S.val (quad a b c d) (flatten (times4 T V)) =
      S.val (quad a b c d) (flatten T) * S.val (quad a b c d) (flatten V) := by
  let u (x : (X × E) × (Y × F) × (Z × G) × U × H) :=
    ((x.1.1,x.2.1.1,x.2.2.1.1,x.2.2.2.1),x.1.2,x.2.1.2,x.2.2.1.2,x.2.2.2.2)
  let v (x : (X × Y × Z × U) × E × F × G × H) :=
    ((x.1.1,x.2.1),(x.1.2.1,x.2.2.1),(x.1.2.2.1,x.2.2.2.1),(x.1.2.2.2,x.2.2.2.2))
  have f : ((quad a b c d).join (quad a b c d)).Follows (quad a b c d) u := by
    intro z x y h
    simp only [Board.agree,quad,trio,duo,u]
    exact ⟨⟨fun e => congrArg Prod.fst (h.1 e),fun e => congrArg Prod.fst (h.2.1 e),
      fun e => congrArg Prod.fst (h.2.2.1 e),fun e => congrArg Prod.fst (h.2.2.2 e)⟩,
      fun e => congrArg Prod.snd (h.1 e),fun e => congrArg Prod.snd (h.2.1 e),
      fun e => congrArg Prod.snd (h.2.2.1 e),fun e => congrArg Prod.snd (h.2.2.2 e)⟩
  have g : (quad a b c d).Follows ((quad a b c d).join (quad a b c d)) v :=
    fun _ _ _ h => ⟨fun e => Prod.ext (h.1.1 e) (h.2.1 e),
      fun e => Prod.ext (h.1.2.1 e) (h.2.2.1 e),
      fun e => Prod.ext (h.1.2.2.1 e) (h.2.2.2.1 e),
      fun e => Prod.ext (h.1.2.2.2 e) (h.2.2.2.2 e)⟩
  rw [← S.tensor]
  exact S.relabel (external (flatten T) (flatten V)) f g (fun _ => rfl)

theorem all4 [Fintype I] [DecidableEq I] (T : I → Four X Y Z U) :
    S.val (quad a b c d) (flatten (copies4 T)) = ∏ i, S.val (quad a b c d) (flatten (T i)) := by
  let u (x : (I → X) × (I → Y) × (I → Z) × (I → U)) (i : I) :=
    (x.1 i,x.2.1 i,x.2.2.1 i,x.2.2.2 i)
  let v (x : I → X × Y × Z × U) :=
    (fun i => (x i).1,fun i => (x i).2.1,fun i => (x i).2.2.1,fun i => (x i).2.2.2)
  have f : (each fun _ : I => quad a b c d).Follows (quad a b c d) u :=
    fun _ _ _ h i => ⟨fun e => congrFun (h.1 e) i,fun e => congrFun (h.2.1 e) i,
      fun e => congrFun (h.2.2.1 e) i,fun e => congrFun (h.2.2.2 e) i⟩
  have g : (quad a b c d).Follows (each fun _ : I => quad a b c d) v :=
    fun _ _ _ h => ⟨fun e => funext fun i => (h i).1 e,fun e => funext fun i => (h i).2.1 e,
      fun e => funext fun i => (h i).2.2.1 e,fun e => funext fun i => (h i).2.2.2 e⟩
  rw [← S.indexed _ (fun i => flatten (T i))]
  exact S.relabel (fun x => ∏ i, flatten (T i) (x i)) f g (fun _ => rfl)

end Ordinary

end
end Planar.Geometry
#print axioms Planar.Geometry.Ordinary.tensor4
#print axioms Planar.Geometry.Ordinary.all4
