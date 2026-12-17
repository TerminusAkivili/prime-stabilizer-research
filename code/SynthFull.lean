import SynthFlags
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

open AllOutcomes (IntegralReturn NormalTest)
open Weyl (Register)

theorem from_blocks (m : Implements s) (e : Elementary p X) (d : Elementary p Y)
    (n : c≠0) (u : t a₀=1)
    (h : IntegralReturn (K p) c t (ringP p)) : Produce s c t true := by
  obtain ⟨J,_,A,a,b,r,hr,_,k,w,g,f⟩ := h
  obtain ⟨l,⟨v⟩⟩ := fit p J
  let Z := ZMod p × Register p l
  obtain ⟨j,q⟩ := flag_injection (p:=p) b v a₀
  let D (i : J) := blockOp (A i)
  let M : Z×Y → Op X X := Function.extend j D 0
  have z : Elementary p Z := both (field_site p) (reg p l)
  have a1 : Balanced (V:=fun _ => X) M := padded_balanced j (block_balanced w)
  have a2 : ∀ i,InRing p (array (M i)) := pad_mem j (fun i => block_mem (k i))
  have a3 (i : J) : D i c=a i • c := congrArg (fun t => t.ofLp) (g i)
  let C (i : Z) (y : Y) := Function.extend j a 0 (i,y)
  refine read_success (v:=C) (flag_gate m e d z a1 a2) n (pivot_ne u) (fun i => ?_) hr ?_
  · funext ⟨y,x⟩;exact congrFun (pad_eval j a3 (i,y)) x
  · funext y
    unfold C
    rw [← q y,j.injective.extend_apply,f]
    rfl

theorem normal_to_circuit (m : Implements s) (e : Elementary p X) (d : Elementary p Y)
    (n : c≠0) (u : t a₀=1) (h : NormalTest (K p) c t) : Produce s c t true :=
  from_blocks m e d n u ((AllOutcomes.ring_return (K p) c t (ringP p) (fun _ => K_star)
    p (Fact.out:p.Prime).two_le (inverse_R p) (fun _ v => sub_K v) (clear_ring p) n a₀ u).mpr h)

theorem FieldModel.full (h : FieldModel s (K p)) (a : Deaconu p)
    (e : Elementary p X) (d : Elementary p Y) (n : c≠0) (u : t a₀=1) :
    Produce s c t true ↔ NormalTest (K p) c t := by
  obtain ⟨θ,b⟩ := h.test
  exact ⟨fun q => q.normal n u θ e le_rfl b,normal_to_circuit (synthesis s a) e d n u⟩

theorem FieldModel.all_outcomes (h : FieldModel s (K p)) (a : Deaconu p)
    (d : Elementary p Y) (u : t a₀=1) : Choose s t true ↔ Joint t := by
  rw [← normal_choice t p]
  apply exists_congr;intro l
  apply exists_congr;intro c
  exact and_congr_right fun n => h.full a (reg p l) d n u

theorem FieldModel.summary (h : FieldModel s (K p)) (a : Deaconu p)
    (d : Elementary p Y) (u : t a₀=1) :
    (Produce s (fun _ : Unit => 1) t false ↔ ∀ i,t i∈K p) ∧
    (Choose s t false ↔ ∀ i,IsAlgebraic ℚ (t i)) ∧ (Choose s t true ↔ Joint t) :=
  ⟨h.none d u,h.algebraic_Q d u,h.all_outcomes a d u⟩

end
end Synthesis
#print axioms Synthesis.from_blocks
#print axioms Synthesis.FieldModel.full
#print axioms Synthesis.FieldModel.summary
