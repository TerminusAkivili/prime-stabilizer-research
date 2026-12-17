import GeoQuad
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

open Board
variable {X Y Z U E F G H I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]
  [Fintype E] [Fintype F] [Fintype G] [Fintype H]
namespace Ordinary
variable (S : Ordinary) (a b c d : Point)

theorem rows (T : Four X Y Z U) (l : E → X) (m : F → Y) (n : G → Z) (o : H → U)
    (f : E → ℂ) (g : F → ℂ) (h : G → ℂ) (i : H → ℂ) :
    S.val (quad a b c d) (flatten (pull4 T l m n o f g h i)) ≤
      S.val (quad a b c d) (flatten T) := by
  let P : Board (X × Y × Z × U) := quad a b c d
  let Q : Board (E × F × G × H) := quad a b c d
  let u (x : E × F × G × H) := (l x.1,m x.2.1,n x.2.2.1,o x.2.2.2)
  have hf : P.Follows Q u := fun _ _ _ k =>
    ⟨fun e => congrArg l (k.1 e),fun e => congrArg m (k.2.1 e),
      fun e => congrArg n (k.2.2.1 e),fun e => congrArg o (k.2.2.2 e)⟩
  have ha : P.Local Q (fun _ y => f y.1) :=
    .atPoint a fun _ _ _ _ _ k => congrArg f (k.1 rfl)
  have hb : P.Local Q (fun _ y => g y.2.1) :=
    .atPoint b fun _ _ _ _ _ k => congrArg g (k.2.1 rfl)
  have hc : P.Local Q (fun _ y => h y.2.2.1) :=
    .atPoint c fun _ _ _ _ _ k => congrArg h (k.2.2.1 rfl)
  have hd : P.Local Q (fun _ y => i y.2.2.2) :=
    .atPoint d fun _ _ _ _ _ k => congrArg i (k.2.2.2 rfl)
  exact S.pull (flatten T) u (fun y => f y.1*g y.2.1*h y.2.2.1*i y.2.2.2)
    hf (((ha.mul hb).mul hc).mul hd)

end Ordinary

theorem flatten_sum (s : Finset I) (T : I → Four X Y Z U) :
    flatten (∑ i ∈ s, T i) = ∑ i ∈ s, flatten (T i) := by
  funext x
  simp only [flatten,sum_apply]

end
end Planar.Geometry
#print axioms Planar.Geometry.Ordinary.rows
