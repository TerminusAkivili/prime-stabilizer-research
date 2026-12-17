import AbelResolution
import AbelHerald
import AbelBest
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
variable {A : Op X Y} {B : Op Y Z} {u a : Label X} {v b : Label Y} {w : Label Z}

variable {T : Type} [AddCommGroup T] [Fintype T] {J : Type} [Fintype J]
    {p : ℕ} {ok : Op X T → Prop} {a : (X → ℂ) → ℝ}

variable {I : Type} [Fintype I] {s : Code X} {t : I → Code X} {F : J → Op X Y}
    {K : AddSubgroup (Label X)} {D : Finset J} {c : ℝ}

open RegisterPath

/-- A complete measurement schedule with the prescribed unsigned
check space, with the final correction still free. -/
def Decodable (p : ℕ) (T : Type) [AddCommGroup T] [Fintype T]
    (K : AddSubgroup (Label X)) :=
  ∃ (J : Type) (_ : Fintype J) (F : J → Op X T), Schedule p F ∧
    ∀ j,F j≠0 → checks (F j)=K

theorem scaled_checks (A : Op X Y) (z : ℂ) (n : z≠0) : checks (z • A)=checks A := by
  ext u
  rw [check_iff,check_iff]
  refine ⟨fun h => ?_,fun h => h.scale z⟩
  have q := h.scale z⁻¹
  rwa [inv_smul_smul₀ n] at q

/-- A single classical record of a complete schedule. -/
def Branch (p : ℕ) (A : Op X Y) :=
  ∃ (J : Type) (_ : Fintype J) (F : J → Op X Y),Schedule p F ∧ ∃ j,F j=A

theorem Live.postselect (l : Live A) (x : Elementary p X) (y : Elementary p Y) :
    ∃ c : ℂ,c≠0 ∧ Branch p (c • A) := by
  have m : Elementary p (X × Y) := fun t => Prod.ext (x _) (y _)
  let k := matrix A
  let b := Weyl.normalize k
  have a : Schedule p (fun _ : Unit => attach (X:=X) b) :=
    .prep b l.ray.normal (Weyl.unit l.ray.1) m
  have r := a.seq (.turn (Clifford.rename (cnot X Y)))
  have u := r.seq (.side (Z:=X × Y) (Clifford.fourier X))
  have v := u.seq (Schedule.read (X:=Dual X) (Y:=X × Y))
  have t := v.seq (Schedule.read (X:=X) (Y:=Y))
  let z := normal X * (Weyl.amplitude k)⁻¹
  have n : z≠0 := mul_ne_zero (normal_ne X) (inv_ne_zero (Weyl.amp_ne l.ray.1))
  refine ⟨z,n,_,_,_,t,(((((),()),()),0),0),?_⟩
  apply LinearMap.ext;intro f
  exact (tap_zero k f).trans (by rw [show kernel k=A from matrix_op A];rfl)

theorem Live.transport (l : Live A) (x : Elementary p X) (y : Elementary p Y) :
    Decodable p Y (checks A) := by
  obtain ⟨z,n,J,m,G,s,i,e⟩ := l.postselect x y
  have b : G i≠0 := by rw [e];exact smul_ne_zero n l.ne
  refine ⟨J,m,G,s,fun j hj => ?_⟩
  rw [s.regular.parallel.checks_eq hj b,e,scaled_checks A z n]

end
end AbelPauli
#print axioms AbelPauli.Live.transport
