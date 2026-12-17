import AncMirror
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
    [AddCommGroup Z] [Fintype Z] {f g : X → ℂ} {A : Op X Y} {B : Op Y Z}
    {u : Label X}
open Postselect (Triple cubic)
open RegisterPath (normal normal_sq normal_ne)
open Planar (cubicUnit unit_cubic)
variable {s : Bench p} {I J : Type} [Fintype I] [Fintype J]
    {F : s.Θ → I → Op X Y} {G : s.Θ → J → Op Y Z}
namespace Ancilla
local notation "𝔽" => ZMod p
local notation "χ" => ZMod.stdAddChar

omit [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] in
theorem side_gram (e : Preserves A) : Preserves (extendOp (Z:=Z) A) := by
  intro f g
  unfold bracket
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun z _ => e (column f z) (column g z)

theorem via_fourier (s : Bench p) (T : Clifford X Y) (v : X×Z → ℂ)
    (h : Gate s (mirror z v)) : Gate s (mirror z (extendOp T.map.toLinearMap v)) := by
  have g (u : Y×Z → ℂ) :
      extendOp T.map.toLinearMap (extendOp T.symm.map.toLinearMap u)=u :=
    funext fun i => congrFun (T.map.apply_symm_apply (column u i.2)) _
  have b (u : X×Z → ℂ) :
      extendOp T.symm.map.toLinearMap (extendOp T.map.toLinearMap u)=u :=
    funext fun i => congrFun (T.map.symm_apply_apply (column u i.2)) _
  exact pull_mirror ((turn s T.symm).side Z) ((turn s T).side Z) (side_gram T.symm.gram)
    g (by rw [b];exact h)

def wave (X : Type) [AddCommGroup X] [Fintype X] (i j : Z) (t : Dual X × Z) :=
  point i t.2-point j t.2

omit [AddCommGroup Z] [Fintype Z] in
theorem uniform (X : Type) [AddCommGroup X] [Fintype X] (i j : Z) :
    extendOp (Clifford.fourier X).map.toLinearMap (point (0,i)-point (0,j))=
      normal X • wave X i j := by
  have d : (Clifford.fourier X).map.toLinearMap (point 0)=fun _ => normal X := by
    funext k
    change normal X*(∑ x,k x*point 0 x)=_
    simp [point,mul_ite]
  rw [map_sub,point_pair,point_pair,extend_pair,extend_pair,d]
  funext t
  exact (mul_sub (normal X) _ _).symm

theorem normal_weight (X : Type) [Fintype X] :
    conj (normal X)*normal X=(Fintype.card X:ℂ)⁻¹ := by
  rw [normal,Complex.conj_ofReal,← sq,← Complex.ofReal_pow,inv_pow,
    Real.sq_sqrt (by positivity),Complex.ofReal_inv,Complex.ofReal_natCast]

theorem two_rows (s : Bench p) (a : Elementary p X) (d : Elementary p Z) (i j : Z) :
    Gate s (mirror (Fintype.card X:ℂ)⁻¹ (wave X i j)) := by
  have e := via_fourier s (Clifford.fourier X) _
    (mirror_swap s (both a d) (0,i) (0,j))
  rwa [uniform,mirror_scale,one_mul,normal_weight] at e

end Ancilla

end
end Synthesis
#print axioms Synthesis.Ancilla.two_rows
