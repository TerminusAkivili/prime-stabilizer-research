import SynthStabilizer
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

variable {J : Type} [Fintype J] {F : J → Op X Y}

theorem schedule (h : Schedule p F) (e : Elementary p X) :
    Elementary p Y ∧ Weighted (ringP p) F := by
  induction h with
  | turn T =>
    exact ⟨transports T e,reversible e (transports T e) (.turn T)⟩
  | side T =>
    have b := separate_axes e
    exact ⟨both (transports T b.1) b.2,(reversible b.1 (transports T b.1) (.turn T)).side⟩
  | prep v k t d =>
    exact ⟨both e d,reversible e (both e d) (.prep v k t d)⟩
  | coin s t => exact ⟨e,weighted_coin s t⟩
  | read =>
    refine ⟨(separate_axes e).2,Weighted.of_all (Channel.read _ _).total
      (fun i => Dens.of_mem fun j => ?_)⟩
    change point j.1 (i,j.2)∈ringP p
    unfold point;split <;> simp
  | mask s =>
    refine ⟨e,Weighted.of_all (Channel.mask s).total (fun i => Dens.of_mem fun j => ?_)⟩
    change (if s j.2=i then point j.1 j.2 else 0)∈ringP p
    unfold point;split_ifs <;> simp
  | split s z hz =>
    refine ⟨fun i => Subtype.ext (e _),Weighted.of_all (Channel.split s z hz).total
      (fun i => Dens.of_mem fun j => ?_)⟩
    change point j.1 (z i+j.2.val)∈ringP p
    unfold point;split <;> simp
  | measure l =>
    exact ⟨e,Weighted.of_all (Channel.pause l).total (fun i => Dens.of_mem (projector l e i))⟩
  | reindex _ b ih => exact ⟨(ih e).1,(ih e).2.rename b⟩
  | seq _ _ ih ik =>
    have d := ih e;have a := ik d.1
    exact ⟨a.1,d.2.seq a.2⟩

theorem scheduled_over (h : Schedule p F) (e : Elementary p X) (j : J) :
    Over (K p) (matrix (F j)) :=
  field_of_branch e (schedule h e).1 (h.regular.safe j)

end
end Synthesis
#print axioms Synthesis.schedule
#print axioms Synthesis.scheduled_over
