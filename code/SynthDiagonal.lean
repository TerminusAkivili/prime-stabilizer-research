import SynthTable
import SynthClock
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

theorem Gate.pull (e : Elementary p X) (d : Elementary p Y)
    {u : Y → ℂ} (g : Gate s (diag u)) (a : X → Y) :
    Gate s (diag (fun x => u (a x))) := by
  have q := table s e d a
  have h := ((Gate.seq (q.eval d) (g.side X)).seq q.neg)
  refine h.clear (z:=0) fun x => ?_
  simp only [LinearMap.comp_apply,push_point,extend_point,diag_point,
    ← left_pair,← point_pair,map_smul,add_neg_cancel]
  funext y; simp only [point_pair,pair,Pi.smul_apply,smul_eq_mul];ring

theorem Gate.times (h : Gate s (diag f)) (k : Gate s (diag g)) :
    Gate s (diag (fun x => f x*g x)) :=
  (h.seq k).on_points (fun _ => by simp [smul_smul])

theorem Gate.one (s : Bench p) (X : Type) [AddCommGroup X] [Fintype X] :
    Gate s (diag (fun _ : X => 1)) :=
  (identity s X).on_points (fun x => by simp)

theorem Gate.power (h : Gate s (diag f)) (n : ℕ) :
    Gate s (diag (fun x => f x^n)) := by
  induction n with
  | zero => simpa using Gate.one s X
  | succ n ih => simp only [pow_succ];exact ih.times h

omit [Fintype I] in
theorem Gate.product {v : I → X → ℂ} (h : ∀ i,Gate s (diag (v i))) (t : Finset I) :
    Gate s (diag (fun x => ∏ i∈t,v i x)) := by
  induction t using Finset.induction_on with
  | empty => simpa using Gate.one s X
  | @insert i v n a =>
    simp only [prod_insert n];exact (h i).times a

theorem root_table (s : Bench p) (e : Elementary p X) (a : X → ℕ) :
    Gate s (diag (fun x => root p^a x)) := by
  obtain ⟨d,h,g,k⟩ := phase_letter s
  let v (i x : X) := d (if x=i then 1 else 0)^a i
  have m (i : X) : Gate s (diag (v i)) :=
    (Gate.pull e (field_site p) h (fun x => if x=i then 1 else 0)).power _
  have r (x : X) : ∏ i,v i x=root p^a x := by
    rw [prod_eq_single_of_mem x (mem_univ _) (fun i _ n => by simp [v,n.symm,g])]
    simp [v,k]
  simpa only [r] using Gate.product m univ

theorem phase_table (s : Bench p) (e : Elementary p X) (u : X → ℂ)
    (k : ∀ x,u x^period p=1) : Gate s (diag u) := by
  choose a _ g using fun x => root_order (k x)
  rw [← funext g]
  exact root_table s e a

end
end Synthesis
#print axioms Synthesis.root_table
#print axioms Synthesis.phase_table
