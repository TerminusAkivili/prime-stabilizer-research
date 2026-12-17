import SynthNormal
import Deterministic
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

open Deterministic (density ProductReturn)
variable {H : I → Op X (Y×X)}

omit [AddCommGroup X] [AddCommGroup Y] [Fintype Y] in
theorem density_action (A : Op X Y) (f : X → ℂ) (y y' : Y) :
    ∑ j : X×X,(matrix A (j.1,y)*conj (matrix A (j.2,y')))*density f j =
      A f y * conj (A f y') := by
  rw [entry_sum A,entry_sum A,map_sum,sum_mul_sum,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [map_mul,density];ring

omit [AddCommGroup X] [AddCommGroup Y] in
theorem concentration (b : Balanced (V:=fun _ => Y×X) H)
    (n : c≠0) (m : mass t=1) {z : I → ℂ} (k : ∀ i,H i c=z i • pair t c) :
    ∑ i,z i*conj (z i)=1 := by
  have e := b.total c
  have a : mass (pair t c)=mass t * mass c := Fidelity.mass_outer _ _
  simp only [k,mass_scale,a,m,one_mul,← sum_mul] at e
  have w := mul_right_cancel₀ (mass_pos n).ne' (e.trans (one_mul _).symm)
  simpa only [Complex.ofReal_sum,Complex.mul_conj,Complex.sq_norm,Complex.ofReal_one]
    using congrArg Complex.ofReal w

omit [AddCommGroup X] [AddCommGroup Y] in
theorem density_product (b : Balanced (V:=fun _ => Y×X) H)
    (d : ∀ i,Dens R (matrix (H i))) (n : c≠0) (m : mass t=1)
    (k : ∀ i,∃ z : ℂ,H i c=z • pair t c) : ProductReturn R c t := by
  choose z r using k
  have h := concentration b n m r
  let U (a : Y×Y) (l : X×X) (j : X×X) (i : I) :=
    matrix (H i) (j.1,a.1,l.1)*conj (matrix (H i) (j.2,a.2,l.2))
  let A (a : Y×Y) (l j : X×X) : R :=
    ⟨∑ i,U a l j i,R.sum_mem fun i _ => d i _ _⟩
  refine ⟨A,fun a l => ?_⟩
  change ∑ j,(∑ i,U a l j i)*density c j=_
  simp only [sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ i,z i*conj (z i)*(density t a*density c l) := by
      apply sum_congr rfl;intro i _
      unfold U;rw [density_action,r]
      simp only [density,pair,Pi.smul_apply,smul_eq_mul,map_mul];ring
    _ = _ := by rw [← sum_mul,h,one_mul]

theorem Certain.product (h : Certain p c t) (e : Elementary p X) (n : c≠0) (m : mass t=1) :
    ProductReturn (ringP p) c t := by
  obtain ⟨I,_,F,q,b⟩ := h
  obtain ⟨d,w,r⟩ := q.weighted () e (cubic_density p)
  apply density_product w r n m
  intro i
  obtain ⟨z,k⟩ := b i
  exact ⟨_,by rw [LinearMap.smul_apply,k,smul_smul]⟩

end
end Synthesis
#print axioms Synthesis.concentration
#print axioms Synthesis.density_product
#print axioms Synthesis.Certain.product
