import SynthWeights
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

omit [Fintype X] [Fintype Y] [Fact p.Prime] in
theorem both (e : Elementary p X) (f : Elementary p Y) :
    Elementary p (X×Y) := fun _ => Prod.ext (e _) (f _)

omit [Fintype X] [Fintype Y] [Fact p.Prime] in
theorem separate_axes (e : Elementary p (X×Y)) :
    Elementary p X ∧ Elementary p Y :=
  ⟨fun x => congrArg Prod.fst (e (x,0)),fun y => congrArg Prod.snd (e (0,y))⟩

omit [Fact p.Prime] in
theorem transports (T : Clifford X Y) (e : Elementary p X) : Elementary p Y := by
  intro y
  obtain ⟨x,k⟩ := T.lab.surjective (y,0)
  have q := congrArg T.lab (e.labels x)
  rw [map_nsmul,k,map_zero] at q
  exact congrArg Prod.fst q

theorem reversible (e : Elementary p X) (t : Elementary p Y)
    (h : Schedule p (fun _ : Unit => A)) :
    Weighted (ringP p) (fun _ : Unit => A) := by
  refine Weighted.of_all h.regular.balanced (fun _ => ?_)
  by_cases z : matrix A=0
  · intro i j;rw [z];simp
  refine ray_born (both e t) ((h.regular.safe ()).matrix_ray z) ?_
  have w (x : X) : mass (A (point x))=1 := by
    have r := h.regular.balanced.column x x
    simpa [bracket_self] using r
  have q : mass (matrix A)=(Fintype.card X:ℝ) := by
    rw [mass,Fintype.sum_prod_type]
    change ∑ x,mass (A (point x))=_
    simp [w]
  rw [q,Complex.ofReal_natCast];simp

theorem projector {H : AddSubgroup (Label X)} (l : Lift H)
    (e : Elementary p X) (w : Dual H) :
    ∀ i,matrix (l.proj w) i∈ringP p := by
  obtain ⟨g,h⟩ : ∃ g,l.proj w g≠0 := by
    by_contra! z;exact l.nonzero w (LinearMap.ext z)
  intro i;rw [matrix,l.on_vec,Pi.smul_apply,smul_eq_mul,sum_apply]
  have s : Elementary p H := fun x => Subtype.ext (e.labels _)
  refine (ringP p).mul_mem (inverse_card s) ((ringP p).sum_mem fun u _ => ?_)
  rw [Pi.smul_apply,smul_eq_mul,shift]
  refine (ringP p).mul_mem (in_ring ?_) ((ringP p).mul_mem (in_ring_p (char_root e _ _)) ?_)
  · rw [inv_pow,shift_root e h (l.eigen w g u),inv_one]
  unfold point;split <;> simp

omit [AddCommGroup X] in
theorem weighted_coin {J : Type} [Fintype J] (s : J → ℂ) (h : mass s=1) :
    Weighted (ringP p) (fun j => s j • (LinearMap.id : Op X X)) := by
  obtain ⟨i,n⟩ : ∃ i,s i≠0 := by by_contra! z; simp [mass,z] at h
  let c (j : J) := if j=i then (s j)⁻¹ else (0:ℂ)
  have a : (fun j => c j • s j • (LinearMap.id : Op X X))=
      fun j => if j=i then LinearMap.id else 0 := by
    funext j;by_cases e : j=i
    · subst j;rw [show c i=(s i)⁻¹ by simp [c],inv_smul_smul₀ n,if_pos rfl]
    simp [c,e]
  refine ⟨c,?_,?_⟩
  · rw [a];intro f g
    rw [sum_eq_single i]
    · simp
    · intro b _ off;simp [off,bracket]
    simp
  intro j;rw [congrFun a j]
  apply Dens.of_mem
  intro x;by_cases e : j=i <;> simp [e,matrix,point]
  split <;> simp

end
end Synthesis
#print axioms Synthesis.reversible
#print axioms Synthesis.projector
#print axioms Synthesis.weighted_coin
