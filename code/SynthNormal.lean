import SynthNecessary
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

open AllOutcomes (NormalTest)

omit [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] in
theorem pair_cancel {a b : Y → ℂ} (n : c≠0) (h : pair a c=pair b c) : a=b := by
  obtain ⟨x,u⟩ := Function.ne_iff.mp n
  exact funext fun j => mul_right_cancel₀ u (congrFun h (j,x))

theorem Produce.normal [FiniteDimensional ℚ L] (h : Produce s c t true) (n : c≠0)
    (z : t a₀=1) (θ : s.Θ) (e : Elementary p X) (b : K p≤L)
    (m : Over L (s.state θ)) : NormalTest L c t := by
  obtain ⟨I,_,F,D,q,v,d⟩ := h
  obtain ⟨i,u,w⟩ := (d θ).2
  obtain ⟨r,g⟩ := (d θ).1 i u
  have l : r≠0 := fun a => w (by rw [g,a,zero_smul])
  choose a k using v rfl θ
  have y : a i=r • t := pair_cancel n ((k i).symm.trans (g.trans (left_pair _ _ _)))
  have p : a i a₀≠0 := by simpa only [y,Pi.smul_apply,smul_eq_mul,z,mul_one]
  intro j
  obtain ⟨x,m,b⟩ := spectral_test n (q.balanced θ) (q.over θ e b m) a k i p j
  refine ⟨x,m.trans ?_,b⟩
  rw [y,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,z,mul_one,mul_div_cancel_left₀ _ l]

theorem Produce.every (h : Produce s c t true) (n : c≠0)
    (z : t a₀=1) (θ : s.Θ) (e : Elementary p X) (m : Over (K p) (s.state θ)) :
    AllOutcomes.IntegralReturn (K p) c t (ringP p) := by
  apply (AllOutcomes.ring_return (K p) c t (ringP p) (fun _ => K_star)
    p (Fact.out:p.Prime).two_le (inverse_R p) (fun _ h => sub_K h) (clear_ring p) n a₀ z).mpr
  exact h.normal n z θ e le_rfl m

theorem Certain.normal (h : Certain p c t) (n : c≠0) (z : t a₀=1) (e : Elementary p X) :
    NormalTest (K p) c t :=
  (h.produce n).normal n z () e le_rfl (cubic_defined p)

end
end Synthesis
#print axioms Synthesis.Produce.normal
#print axioms Synthesis.Produce.every
#print axioms Synthesis.Certain.normal
