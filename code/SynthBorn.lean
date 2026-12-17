import SynthPhase
import SynthField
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

/-- A common nonzero multiplier, including for zero vectors. -/
def Over {I : Type} (L : Subfield ℂ) (v : I → ℂ) :=
  ∃ z : ℂ,z≠0 ∧ ∀ i,z*v i∈L

def Dens {I : Type} (R : Subring ℂ) (v : I → ℂ) :=
  ∀ i j,v i*conj (v j)∈R

theorem support_size (h : Ray f) (x : X) (nx : f x≠0) :
    mass f=Fintype.card (moves f)*‖f x‖^2 := by
  have q : ∑ i : moves f,‖f (i.val+x)‖^2=mass f := by
    unfold mass
    rw [← sum_filter_of_ne (fun y (_ : y∈univ) (hy : ‖f y‖^2≠0) =>
      show f y≠0 by intro k; simp [k] at hy)]
    refine sum_bij (fun i _ => i.val+x) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i _
      exact mem_filter.mpr ⟨mem_univ _,move_ne (by simp) nx⟩
    · intro i _ j _ e;exact Subtype.ext (add_right_cancel e)
    intro y hy
    exact ⟨⟨y-x,h.diff nx (mem_filter.mp hy).2⟩,mem_univ _,sub_add_cancel _ _⟩
  rw [← q]
  have e (i : moves f) : ‖f (i.val+x)‖=‖f x‖ :=
    h.flat_abs (move_ne (by simp) nx) nx
  simp [e]

theorem ray_born (d : Elementary p X) (h : Ray f) (c : (mass f:ℂ)∈ringP p) :
    Dens (ringP p) f := by
  intro y x
  by_cases u : f x=0
  · simp [u]
  by_cases v : f y=0
  · simp [v]
  have j : Elementary p (moves f) := fun i => Subtype.ext (d _)
  have e : f x*conj (f x)∈ringP p := by
    have w := (ringP p).mul_mem (inverse_card j) c
    rw [support_size h x u,Complex.ofReal_mul,Complex.ofReal_natCast,
      inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)] at w
    rwa [Complex.mul_conj,← Complex.sq_norm]
  have b := (ringP p).mul_mem (in_ring (ratio_root d h u v)) e
  rwa [← mul_assoc,div_mul_cancel₀ _ u] at b

theorem ray_over (d : Elementary p X) (h : Ray f) : Over (K p) f := by
  obtain ⟨x,u⟩ : ∃ x,f x≠0 := by by_contra! k;exact h.1 (funext k)
  refine ⟨_,inv_ne_zero u,fun i => ?_⟩
  by_cases t : f i=0
  · simp [t]
  rw [← div_eq_inv_mul];exact sub_K (in_ring (ratio_root d h u t))

theorem field_of_branch (d : Elementary p X) (e : Elementary p Y) (h : Safe A) :
    Over (K p) (matrix A) := by
  by_cases t : matrix A=0
  · exact ⟨1,one_ne_zero,by simp [t]⟩
  exact ray_over (fun i => Prod.ext (d _) (e _)) (h.matrix_ray t)

end
end Synthesis
#print axioms Synthesis.support_size
#print axioms Synthesis.ray_born
#print axioms Synthesis.field_of_branch
