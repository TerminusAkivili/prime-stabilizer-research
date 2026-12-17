import GeoCode
import GeoRank
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

section
variable {L X Y Z U : Type} [Fintype L] [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]
  [AddCommGroup L] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup U]
  (a : L →+ X) (b : L →+ Y) (c : L →+ Z) (d : L →+ U)

def flattenings : Cuts where
  a := logRank a (b.prod (c.prod d))
  b := logRank b (a.prod (c.prod d))
  c := logRank c (a.prod (b.prod d))
  d := logRank d (a.prod (b.prod c))
  h := logRank (a.prod b) (c.prod d)
  v := logRank (a.prod d) (b.prod c)
  cross := logRank (a.prod c) (b.prod d)

theorem cut_ranks (h : Function.Injective (fun i => (a i,b i,c i,d i))) :
    flattenings a b c d = projected a b c d := by
  unfold flattenings projected
  congr 1
  all_goals
    apply logRank_eq
    intro i j e
    apply h
    simp only [AddMonoidHom.prod_apply,Prod.mk.injEq] at e ⊢
    tauto
end

/-- The external spectral assertion of ATG Theorem A.1, only at four
sites. The measure is standard Gaussian, the threshold uses strict
inequality, and each of the seven log ranks is a complex matrix rank. -/
def CodeFormula (S : Ordinary) : Prop :=
  ∀ {L X Y Z U : Type} [Fintype L] [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]
    [AddCommGroup L] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup U]
    (a : L →+ X) (b : L →+ Y) (c : L →+ Z) (d : L →+ U),
    Function.Injective (fun i => (a i,b i,c i,d i)) →
    ∀ p q r s : Point, S.val (quad p q r s) (indicator4 a b c d) =
      exp (gaussian (price (flattenings a b c d) p q r s))

theorem CodeFormula.gaussian {S : Ordinary} (h : CodeFormula S) : GaussianLaw S := by
  intro L X Y Z U _ _ _ _ _ _ _ _ _ _ a b c d k p q r s
  rw [h a b c d k,cut_ranks a b c d k]

end
end Planar.Geometry
#print axioms Planar.Geometry.cut_ranks
#print axioms Planar.Geometry.CodeFormula.gaussian
