import HepSphere

namespace Heptad
open Finset RankTransfer ComplexConjugate AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open SevenBits (bit wt pm)
open SevenFlags (Labels phase)
open scoped Classical BigOperators
noncomputable section
variable {n i j a b c d r u v w : ℕ}
variable {x y : ℂ} {ψ : Inp} {f g : Reg → ℂ} {s t : Code Reg}
   {A : Op Reg Out} {l m : Labels}
variable {Ω : Type} [TopologicalSpace Ω] {X Y Z : C(Ω,ℝ)}
    {E : C(Ω,ℝ) →ₗ[ℝ] ℝ}

theorem Spherical.moments (h : Spherical E X Y Z) :
    E (Z^4)=1/5 ∧ E (Z^6)=1/7 := by
  have a := h.diagonals 2
  have b := h.diagonals 3
  have c := h.axes 2
  have d := h.axes 3
  norm_num at a b c d
  rw [sphere_four h.unit,map_sub,map_smul,map_smul,h.normal,c] at a
  rw [sphere_six h.unit,map_sub,map_smul,map_smul,c,d] at b
  simp only [smul_eq_mul] at a b;constructor <;> linarith

def blochValue (X Y Z : C(Ω,ℝ)) := (1/2:ℝ) • (1-threeDirs X Y Z 6)

theorem Spherical.means (h : Spherical E X Y Z) :
    E ((1/3:ℝ) • blochValue X Y Z)=2/21 ∧ E ((1/2:ℝ) • blochValue X Y Z)=1/7 := by
  have t := h.axes 3
  norm_num at t;rw [h.moments.2] at t
  norm_num [map_smul,blochValue,map_sub,t,h.normal]

open SevenGame (m3)
theorem bloch_at (t : Ω) (a b : ℂ)
    (p : X t=2*(a.re*b.re+a.im*b.im)) (q : Y t=2*(a.re*b.im-a.im*b.re))
    (r : Z t=Complex.normSq a-Complex.normSq b) : blochValue X Y Z t=m3 a b := by
  simp only [blochValue,threeDirs,ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.pow_apply,
    ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,m3]
  rw [← p,← q,← r];ring

theorem diagonal_input (a b : ℂ) (x : ℝ)
    (p : 2*(a.re*b.re+a.im*b.im)=x) (q : 2*(a.re*b.im-a.im*b.re)=x)
    (r : Complex.normSq a-Complex.normSq b=x) (u : x^2=1/3) :
    m3 a b/2=2/9 ∧ m3 a b/3=4/27 := by
  have t : x^6=1/27 := by rw [show 6=2*3 by decide,pow_mul,u];norm_num
  rw [m3,p,q,r,t];norm_num

end

end Heptad
#print axioms Heptad.Spherical.moments
#print axioms Heptad.Spherical.means
#print axioms Heptad.bloch_at
#print axioms Heptad.diagonal_input
