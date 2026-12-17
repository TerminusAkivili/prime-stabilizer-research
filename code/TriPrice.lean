import TriDiff
import Mathlib.FieldTheory.Finite.Basic
open Finset Real AffinePhase Gauss ComplexConjugate
open scoped Classical
namespace Planar
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A B C : Type} {u : Corner}
    [AddCommGroup A] [Module (ZMod p) A]
    [AddCommGroup B] [Module (ZMod p) B]
    [AddCommGroup C] [Module (ZMod p) C] [Fintype A] [Fintype B] [Fintype C]
    (P : ThreeChart u)
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)

def reflected {A B C : Type} (f : Tri A B C) : Tri A B C := fun v => conj (f v)

theorem double_bound {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (cmp : x*x ≤ y*y) (prod : x*y ≤ r*r) : x ≤ r := by
  have h : x ≤ y := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h hx]

namespace Chirps
variable (L : Submodule (ZMod p) (triple A B C)) (T : Bil p (triple A B C))

theorem compare :
    P.val (phase L T) * P.val (phase L T) ≤
    P.val (reflected (phase L T)) * P.val (reflected (phase L T)) := by
  obtain ⟨a,b,h⟩ := ZMod.sq_add_sq p (-1)
  let rot {V : Type} [AddCommGroup V] [Module F V] (x : V × V) :=
    (a • x.1+b • x.2,-b • x.1+a • x.2)
  rw [← P.tensor,← P.tensor]
  apply le_trans _ (P.pull _ (rot (V:=A)) (rot (V:=B)) (rot (V:=C))
    (fun _ => 1) (fun _ => 1) (fun _ => 1))
  apply le_of_eq
  congr 1
  funext x
  simp only [picked,one_mul]
  exact rotate L T h (x.1.1,x.2.1.1,x.2.2.1) (x.1.2,x.2.1.2,x.2.2.2)

theorem dual_dim (X : Type) [AddCommGroup X] [Module F X] [Fintype X]
    [Fintype (X →ₗ[F] F)] : dim (X × (X →ₗ[F] F)) = dim X + dim X := by
  letI := Module.Finite.of_finite (R:=F) (M:=X)
  let t := (Module.finBasis F X).toDualEquiv
  rw [dim_prod,dim,dim,Fintype.card_congr t.symm.toEquiv]

set_option maxHeartbeats 350000 in
theorem mixed (odd : (2:F) ≠ 0) :
    P.val (phase L T) * P.val (reflected (phase L T)) ≤
      exp (u.charge (dim A) (dim B) (dim C)) * exp (u.charge (dim A) (dim B) (dim C)) := by
  letI := dualFinite p (triple A B C)
  letI := dualFinite p A
  letI := dualFinite p B
  letI := dualFinite p C
  letI := Fintype.ofFinite L
  letI := Fintype.ofFinite (ann L)
  have eq : times3 (phase L T) (reflected (phase L T)) =
      spread ((fun s x => nu L * kernel s x) ∘ west L T) (kernel ∘ north L T)
        (kernel ∘ east L T) := by
    funext v
    rcases v with ⟨x,y,z⟩
    simp only [times3,reflected,difference L T odd,spread,Function.comp_apply]
    apply sum_congr rfl
    intro i _
    rw [mul_assoc (nu L),mul_assoc (nu L),mul_assoc (nu L),factor]
  rw [← P.tensor,eq,← exp_add,Corner.charge_add]
  apply (P.transform (west L T) (north L T) (east L T)
    (fun s x => nu L * kernel s x) kernel kernel).trans
  have hcode := Codes.upper (p:=p) (V:=Source L) (A:=A × (A →ₗ[F] F)) 
    (B:=B × (B →ₗ[F] F)) (C:=C × (C →ₗ[F] F)) P (west L T) (north L T) (east L T)
  rw [dual_dim (p:=p) A,dual_dim (p:=p) B,dual_dim (p:=p) C] at hcode
  exact hcode

theorem pure_cost (odd : (2:F) ≠ 0) :
    P.val (phase L T) ≤ exp (u.charge (dim A) (dim B) (dim C)) :=
  double_bound (P.pos _) (P.pos _) (exp_pos _).le (compare P L T) (mixed P L T odd)

end Chirps

theorem ThreeChart.stabilizer (odd : (2:F) ≠ 0) (f : Tri A B C) (hf : Form p f) :
    P.val f ≤ exp (u.charge (dim A) (dim B) (dim C)) := by
  by_cases h : f=0
  · rw [h,P.zero]; exact (exp_pos _).le
  obtain ⟨o,L,T,l,c,e⟩ := Chirps.center (hf.to_stabilizer odd h)
  have eq : f = picked (Chirps.phase L T) (fun x => x-o.1) (fun y => y-o.2.1)
      (fun z => z-o.2.2) (fun x => c*χ (l (x,0,0)))
      (fun y => χ (l (0,y,0))) (fun z => χ (l (0,0,z))) := by
    funext v
    rcases v with ⟨x,y,z⟩
    have hl : l (x,y,z) = l (x,0,0)+l (0,y,0)+l (0,0,z) := by
      rw [← map_add,← map_add]
      simp
    rw [e,hl,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,picked]
    simp only [mul_assoc]
    rfl
  rw [eq]
  exact (P.pull _ _ _ _ _ _ _).trans (Chirps.pure_cost P L T odd)

end
end Planar
#print axioms Planar.ThreeChart.stabilizer
