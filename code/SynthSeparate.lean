import SynthAsymmetric
import SynthRepeat
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
namespace Qubit

open Weyl (normalize amplitude amp_ne unit restore)
open Complex (conj_mul' sq_norm)

theorem cube_separation {s : Bench p} (h : FieldModel s (K p))
    {Y : Type} [AddCommGroup Y] [Fintype Y] [Nontrivial Y] (d : Elementary p Y) :
    ∃ t : Y → ℂ,t 0=1 ∧ Selectable s t false ∧ ¬Selectable s t true := by
  let t (i : Y) := if i=0 then (1:ℂ) else cubeRoot
  have a : t 0=1 := if_pos rfl
  refine ⟨t,a,?_,?_⟩
  · rw [selectable_iff h.test.choose d,h.algebraic_Q d a]
    intro i;unfold t;split
    · exact isAlgebraic_one
    exact cube_algebraic
  rintro ⟨n,c,g,q⟩
  have u := h.normal_necessary (reg p n) g a q
  obtain ⟨L,k,m⟩ := (normal_choice t p).mp ⟨n,c,g,u⟩
  obtain ⟨i,b⟩ := exists_ne (0:Y)
  exact cube_excluded k (by simpa [t,b] using m i)

theorem nonflat (u : conj z∉generated z) : ¬Ray (normalize (vec z)) := by
  intro g
  have k : Ray (vec z) := by simpa only [restore] using g.scale (amp_ne (nz_vec z))
  apply u
  by_cases b : z=0
  · rw [b,map_zero];exact (generated 0).zero_mem
  have eq : ‖z‖=1 := by simpa using k.flat_abs (x:=1) (y:=0) (by simpa) (by simp)
  have t : conj z=z⁻¹ := inv_eq_of_mul_eq_one_left
    (by rw [conj_mul'];simp [eq]) |>.symm
  rw [t];exact (generated z).inv_mem (IntermediateField.mem_adjoin_simple_self _ _)

theorem cannot_conjugate (u : conj z∉generated z) :
    ¬Protocol (known (field_site 2) (unit (nz_vec z)) (nonflat u))
      (fun _ : Unit => 1) (vec (conj z)) false := by
  have b : normalize (vec z) 0≠0 := by
    simp [Weyl.normalize,amp_ne (nz_vec z)]
  have l : K 2 ≤ (generated z).toSubfield :=
    fun a h => (generated z).algebraMap_mem ⟨_,algContains 2 h⟩
  have g : Over (generated z).toSubfield (normalize (vec z)) := by
    refine ⟨_,amp_ne (nz_vec z),fun i => ?_⟩
    change (amplitude (vec z) • normalize (vec z)) i∈_
    rw [restore]
    rcases split i with rfl|rfl
    · rw [vec_zero];exact (generated z).one_mem
    rw [vec_one];exact IntermediateField.mem_adjoin_simple_self _ _
  intro q
  have t := (known_ratios (field_site 2) (unit (nz_vec z)) (nonflat u) b
    (field_site 2) (vec_zero (conj z))).1.mp q 1
  rw [vec_one] at t
  exact u (source_minimal l g t)

theorem asymmetric_example :
    ∃ z : ℂ,Transcendental ℚ z ∧ ∃ g : ¬Ray (normalize (vec z)),
      ¬Protocol (known (field_site 2) (unit (nz_vec z)) g)
        (fun _ : Unit => 1) (vec (conj z)) false := by
  obtain ⟨x,y,h⟩ := independent_reals
  exact ⟨_,h.transcendental,nonflat h.obstruction,cannot_conjugate h.obstruction⟩

end Qubit

end
end Synthesis
#print axioms Synthesis.Qubit.cube_separation
#print axioms Synthesis.Qubit.asymmetric_example
