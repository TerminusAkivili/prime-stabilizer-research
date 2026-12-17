import ExactInput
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
open Matrix
open Weyl (Register)
variable {C : Type} [AddCommGroup C] [Fintype C] {c : C → ℂ} {U : Matrix Y X ℂ}

open Deterministic (density)
variable {t : Y → ℂ}

omit [AddCommGroup X] in
theorem unit_ne (h : mass f=1) : f≠0 := (mass_zero _).not.mp (by rw [h];exact one_ne_zero)

omit [AddCommGroup X] in
theorem unit_iff : Catalytic.unit f ↔ mass f=1 := by
  rw [← Complex.ofReal_inj]
  simp only [mass,Complex.ofReal_sum,Complex.ofReal_one,Complex.sq_norm,Catalytic.unit,
    Complex.mul_conj]

omit [AddCommGroup X] [AddCommGroup Y] in
theorem total_scalars {F : I → Op X Y} (b : Balanced (V:=fun _ => Y) F)
    (a : mass f=1) (d : mass t=1) {r : I → ℂ} (e : ∀ i,F i f=r i • t) :
    Catalytic.unit r := by
  have h := b.total f
  rw [unit_iff]
  unfold mass
  simpa only [e,mass_scale,d,a,mul_one] using h

theorem unit_sums {J : Type} [Fintype J] {r : J → ℂ} (h : Catalytic.unit r) (a b : ℂ) :
    ∑ j,r j*a*conj (r j*b)=a*conj b := by
  calc
    _ = (∑ j,r j*conj (r j))*(a*conj b) := by
      rw [sum_mul]
      exact sum_congr rfl fun j _ => by rw [map_mul];ring
    _ = _ := by rw [show ∑ j,r j*conj (r j)=1 from h,one_mul]

/-- Physical success with probability one. Equality of the unconditioned
joint density with the product projector forces return on each record. -/
def Prepares (p : ℕ) [Fact p.Prime] (c : C → ℂ) (t : Y → ℂ) :=
  ∃ (r : ℕ) (I : Type) (_ : Fintype I) (F : (cubes p).Θ → I → Op C (Y×C)),
    Allot (cubes p) r F ∧ ∀ a b,
      ∑ i,F () i c a*conj (F () i c b)=pair t c a*conj (pair t c b)

theorem prepares_iff (m : mass c=1) (u : mass t=1) :
    Prepares p c t ↔ Certain p c t := by
  rw [certain_iff]
  constructor
  · rintro ⟨r,I,i,F,h,e⟩
    have a : PureMarginal (fun j => F () j c) (pair t c) :=
      ⟨1,fun x y => by rw [one_mul];exact e x y⟩
    exact ⟨I,i,F,h.raw,a.refine (pair_ne (unit_ne u) (unit_ne m))⟩
  rintro ⟨I,i,F,h,e⟩
  choose z d using e
  obtain ⟨r,l⟩ := h.allot
  have b : mass (pair t c)=1 := by rw [mass_pair,m,u,one_mul]
  have a := total_scalars (h.net.balanced ()) m b d
  refine ⟨r,I,i,F,l,fun x y => ?_⟩
  simp only [d,Pi.smul_apply,smul_eq_mul,unit_sums a]

end
end Synthesis
#print axioms Synthesis.prepares_iff
