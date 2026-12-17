import HepOptimal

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

/-- Unit length, normalization, and equal even moments in equal-length
directions. This applies to any rotation-invariant spherical average. -/
structure Spherical (E : C(Ω,ℝ) →ₗ[ℝ] ℝ) (X Y Z : C(Ω,ℝ)) : Prop where
  unit : X^2+Y^2+Z^2=1
  normal : E 1=1
  equal : ∀ (a b c d e g : ℝ),a^2+b^2+c^2=d^2+e^2+g^2 → ∀ n : ℕ,
    E ((a • X+b • Y+c • Z)^(2*n))=E ((d • X+e • Y+g • Z)^(2*n))

def sixDirs (X Y Z : C(Ω,ℝ)) (m : ℕ) :=
  (X+Y)^m+(X-Y)^m+(Y+Z)^m+(Y-Z)^m+(Z+X)^m+(Z-X)^m
def threeDirs (X Y Z : C(Ω,ℝ)) (m : ℕ) := X^m+Y^m+Z^m

theorem Spherical.axes (h : Spherical E X Y Z) (m : ℕ) :
    E (threeDirs X Y Z (2*m))=3*E (Z^(2*m)) := by
  have x := h.equal 1 0 0 0 0 1 (by norm_num) m
  have y := h.equal 0 1 0 0 0 1 (by norm_num) m
  simp only [zero_smul,one_smul,add_zero,zero_add] at x y
  rw [threeDirs,map_add,map_add,x,y];ring

theorem Spherical.diagonals (h : Spherical E X Y Z) (m : ℕ) :
    E (sixDirs X Y Z (2*m))=6*(2^m*E (Z^(2*m))) := by
  have k (a b c : ℝ) (e : a^2+b^2+c^2=2) :
      E ((a • X+b • Y+c • Z)^(2*m))=2^m*E (Z^(2*m)) := by
    rw [h.equal a b c 0 0 (Real.sqrt 2) (by norm_num [e]),zero_smul,zero_smul,zero_add,zero_add,
      smul_pow,map_smul,smul_eq_mul,pow_mul (Real.sqrt 2),Real.sq_sqrt (by norm_num)]
  have a := k 1 1 0 (by norm_num)
  have b := k 1 (-1) 0 (by norm_num)
  have c := k 0 1 1 (by norm_num)
  have d := k 0 1 (-1) (by norm_num)
  have e := k 1 0 1 (by norm_num)
  have f := k (-1) 0 1 (by norm_num)
  simp only [zero_smul,one_smul,add_zero,zero_add,neg_smul,← sub_eq_add_neg] at a b c d e f
  rw [sixDirs,map_add,map_add,map_add,map_add,map_add,a,b,c,d,add_comm Z X,e,sub_eq_add_neg Z X,
    add_comm Z (-X),f];ring

theorem sphere_four (h : X^2+Y^2+Z^2=1) :
    sixDirs X Y Z 4=(6:ℝ) • (1:C(Ω,ℝ)) - (2:ℝ) • threeDirs X Y Z 4 := by
  have p : X^2+Y^2+Z^2=1 := h
  apply ContinuousMap.ext;intro t
  have q := DFunLike.congr_fun p t
  simp only [sixDirs,threeDirs,ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.pow_apply,
    ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul] at q ⊢
  linear_combination 6 * (X t ^ 2 + Y t ^ 2 + Z t ^ 2 + 1) * q

theorem sphere_six (h : X^2+Y^2+Z^2=1) :
    sixDirs X Y Z 6=(30:ℝ) • threeDirs X Y Z 4 - (26:ℝ) • threeDirs X Y Z 6 := by
  apply ContinuousMap.ext;intro t
  have q := DFunLike.congr_fun h t
  simp only [sixDirs,threeDirs,ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.pow_apply,
    ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.one_apply] at q ⊢
  linear_combination 30 * (X t ^ 4 + Y t ^ 4 + Z t ^ 4) * q

end

end Heptad
#print axioms Heptad.Spherical.axes
#print axioms Heptad.Spherical.diagonals
#print axioms Heptad.sphere_four
#print axioms Heptad.sphere_six
