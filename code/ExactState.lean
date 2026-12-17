import ExactDensity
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
open Catalytic (withEnvironment isometry_environment)
variable {t : Y → ℂ}

omit [Fintype I] [Fintype J] [Fact p.Prime] in
theorem Admissible.pull {u : I → ℂ} {v : J → ℂ} (h : Admissible p u) (f : J → I)
    (b : ∀ j,v j=u (f j)) : Admissible p v := by
  obtain ⟨⟨L,k,l⟩,r⟩ := h
  exact ⟨⟨L,k,fun j => by rw [b];exact l _⟩,fun j => by rw [b];exact r _⟩

omit [AddCommGroup Y] [AddCommGroup X] [AddCommGroup Z] [Fintype Y] [Fintype Z] in
theorem environment_action (U : Matrix Y X ℂ) (r : Z → ℂ) (v : X → ℂ) :
    linear (withEnvironment U r) v=pair (linear U v) (fun j => conj (r j)) := by
  funext ⟨y,j⟩
  change ∑ x,U y x*conj (r j)*v x=(∑ x,U y x*v x)*conj (r j)
  rw [sum_mul];exact sum_congr rfl fun _ _ => by ring

theorem with_discard [DecidableEq X] (a : Elementary p X) (b : Elementary p Y)
    (d : Elementary p Z) (m : Implements (cubes p)) (h : Uᴴ*U=1)
    (r : Z → ℂ) (n : mass r=1)
    (e : Admissible p (fun u : (Y×Z)×X => withEnvironment U r u.1 u.2)) :
    ∃ (k : ℕ) (c : Register p k → ℂ),mass c=1 ∧ Catalyzes p c (linear U) := by
  obtain ⟨k,c,u,q⟩ := implement_entries a (both b d) m e (isometry_environment U h r
    (unit_iff.mpr n))
  exact ⟨k,c,u,q.drop _ (environment_action U r)⟩

theorem prepare_of_admissible (b : Elementary p Y) (m : Implements (cubes p))
    (u : mass t=1) (h : Admissible p (density t)) :
    ∃ (n : ℕ) (c : Register p n → ℂ),mass c=1 ∧ Prepares p c t := by
  let U := Matrix.of fun y (_ : Unit) => t y
  have a : Elementary p Unit := fun _ => Subsingleton.elim _ _
  have f : Uᴴ*U=1 := by
    ext i j
    have r : ∑ y,t y*conj (t y)=1 := unit_iff.mpr u
    simpa [U,Matrix.mul_apply,Complex.star_def,mul_comm] using r
  have s : Admissible p (fun i : (Y×Y)×Unit => withEnvironment U t i.1 i.2) :=
    h.pull Prod.fst (fun _ => rfl)
  obtain ⟨n,c,g,q⟩ := with_discard a b b m f t u s
  have r := q.on_ray a (ray_point ()) (mass_point _)
  have v : linear U (point ())=t := funext fun y => linear_point U () y
  rw [v] at r
  exact ⟨n,c,g,(prepares_iff g u).mpr r⟩

theorem deterministic_state (b : Elementary p Y) (d : Deaconu p) (u : mass t=1) :
    (∃ (n : ℕ) (c : Register p n → ℂ),mass c=1 ∧ Prepares p c t) ↔
      Admissible p (density t) := by
  refine ⟨?_,prepare_of_admissible b (synthesis _ d) u⟩
  rintro ⟨n,c,g,h⟩
  exact ((prepares_iff g u).mp h).admissible (reg p n) (unit_ne g) u

end
end Synthesis
#print axioms Synthesis.with_discard
#print axioms Synthesis.deterministic_state
