import SynthReturn
import RingPadding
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
variable {c : X → ℂ} {t : Y → ℂ} {a₀ : Y} {all : Bool}

open AllOutcomes (Space vector hull rep Multiplier NormalTest)
open scoped InnerProductSpace
variable {H : I → Op X (Y×X)}

omit [AddCommGroup X] in
theorem inner (u v : Space X) : ⟪u,v⟫_ℂ=bracket u.ofLp v.ofLp := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun _ _ => (RCLike.inner_apply _ _).trans (mul_comm _ _)

omit [AddCommGroup X] [AddCommGroup Y] in
theorem weighted_law (b : Balanced (V:=fun _ => Y×X) H) {d : I → ℂ} (r : ∀ i,d i≠0)
    (u v : Space X) : ⟪u,v⟫_ℂ=∑ j : I×Y,((‖d j.1‖^2)⁻¹:ℝ) *
      bracket (d j.1 • row (H j.1 u.ofLp) j.2) (d j.1 • row (H j.1 v.ofLp) j.2) := by
  rw [inner,← b u.ofLp v.ofLp,Fintype.sum_prod_type]
  apply sum_congr rfl;intro i _
  rw [bracket,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [bracket_scale_left,bracket_scale,← mul_assoc (conj (d i)),Complex.conj_mul',
    Complex.ofReal_inv,Complex.ofReal_pow,inv_mul_cancel_left₀ (by simp [r])]
  rfl

omit [AddCommGroup X] [AddCommGroup Y] in
set_option maxHeartbeats 900000 in
theorem spectral_test [FiniteDimensional ℚ L] (n : c≠0)
    (b : Balanced (V:=fun _ => Y×X) H) (o : ∀ i,Over L (matrix (H i)))
    (a : I → Y → ℂ) (e : ∀ i,H i c=pair (a i) c)
    (i : I) (w : a i a₀≠0) (j : Y) :
    ∃ z : Multiplier L c,z.val=a i j/a i a₀ ∧ AllOutcomes.Normal (V:=hull L c) (rep L c z) := by
  choose d r u using o
  let M (k : I×Y) (x y : X) : L := ⟨_,u k.1 (y,k.2,x)⟩
  let g (k : I×Y) := d k.1*a k.1 k.2
  have op (k : I×Y) (x : X) (v : X → ℂ) :
      ∑ y,M k x y • v y=(d k.1 • row (H k.1 v) k.2) x := by
    change ∑ y,d k.1*matrix (H k.1) (y,k.2,x)*v y=d k.1*(H k.1 v) (k.2,x)
    simp only [mul_assoc,← mul_sum,← entry_sum]
  have ev (k : I×Y) (x) : ∑ y,M k x y • c y=g k*c x := by
    rw [op,e];simp [row,pair,g,mul_assoc]
  have z : g (i,a₀)≠0 := mul_ne_zero (r _) w
  have fm (k : I×Y) (v : X → ℂ) :
      (fun x => ∑ y,M k x y • v y)=d k.1 • row (H k.1 v) k.2 := funext fun x => op _ _ _
  have law := weighted_law b r
  have tower : IsScalarTower ℚ L ℂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  obtain ⟨z,f,h⟩ := @AllOutcomes.necessary L _ _ X _ c _ tower _ (I×Y) _ n M g ev
    (fun k => (‖d k.1‖^2)⁻¹) (fun k => inv_pos.mpr (pow_pos (norm_pos_iff.mpr (r _)) _))
    (fun x y => by
      apply (law x y).trans
      apply sum_congr rfl;intro m _
      rw [inner]
      exact congrArg (fun t : ℂ => (((‖d m.1‖^2)⁻¹:ℝ):ℂ)*t)
        (congrArg₂ bracket (fm m x.ofLp).symm (fm m y.ofLp).symm)) (i,j) (i,a₀) z
  exact ⟨z,f.trans (mul_div_mul_left _ _ (r i)),h⟩

end
end Synthesis
#print axioms Synthesis.weighted_law
#print axioms Synthesis.spectral_test
