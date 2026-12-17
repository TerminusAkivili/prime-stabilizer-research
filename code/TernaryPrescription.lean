import TernaryWeightRows

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

open AbelPauli RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {k h : Fin r → V n} {s t : W r} {v x z : V n} {f g : W n → ℂ}
    {K : AddSubgroup (Label (W n))}

def lone (v : V n) : Fin 1 → V n := fun _ => v

theorem lone_good (h : v≠0) : Good (lone v) := by
  have t : Ahead (zeroRows n) v :=
    ⟨fun i => Fin.elim0 i,by rintro ⟨y,p⟩;simp [lin_apply] at p;contradiction⟩
  have e : lone v=sn (zeroRows n) v := funext fun i => by
    rw [Subsingleton.elim i (Fin.last 0),sn_last];rfl
  rw [e]
  exact (start_good _).next t

theorem lone_result (lo : 4≤n) (hi : n≤6) (h : v≠0) (q : Aim) :
    ∃ t : Node, t.fixed=(initial n (weight v)).preset ∧
      triplePay t.adaptive=(initial n (weight v)).adapt ∧
      (score t.adaptive 0).any=(initial n (weight v)).at0 ∧
      (score t.adaptive 1).any=(initial n (weight v)).atN ∧
      (score t.adaptive 2).any=(initial n (weight v)).atN ∧
      (reward n q).fixed (n-2) (lone v)=read q t.fixed ∧
      ∀ s,(reward n q).adaptive (n-2) (lone v) s=promise q t s := by
  obtain ⟨t,g,l,b,d,i,j,z⟩ := initial_ok lo hi (weight_pos h) (weight_le _)
  obtain ⟨P,p⟩ := by_weight l
  have c := g.sound (reward_ok hi q) hi (d:=n-2) (by omega)
  have e (s : Q) : Rel P (t.f.H n 1) (lone v) s s := by
    intro u
    rw [Subsingleton.elim u 0]
    exact ⟨axis 0,by rw [lin_axis,p];rfl,(axis_dot s _).symm⟩
  refine ⟨t,b,d,i,j,z,?_,fun s => ?_⟩
  · exact ((reward n q).fixed_rel _ c.good (lone_good h) (e 0)).symm.trans c.fixed
  exact ((reward n q).adv_rel _ c.good (lone_good h) (e s)).symm.trans (c.adaptive s)

theorem prescribed (lo : 4≤n) (hi : n≤6) (h : v≠0) (q : Aim) :
    IsGreatest (fixedAfter (lone_good h) (task n q) (strange n))
      (chance n (read q (initial n (weight v)).preset)) ∧
    IsGreatest (feedbackAfter (lone_good h) (task n q) (strange n))
      (chance n (read q (initial n (weight v)).adapt)) := by
  obtain ⟨t,b,d,_,_,_,p,y⟩ := lone_result lo hi h q
  have e : n=1+(n-2)+1 := by omega
  rw [← b,← p,← d]
  refine ⟨(calibrated n q).fixedFirst (lone_good h) e,?_⟩
  have f := (calibrated n q).feedbackFirst (lone_good h) e
  rw [wire_sum] at f
  simp only [y,promise,code_wire] at f
  rw [triplePay,read_add,read_add]
  exact f

theorem first_syndromes (lo : 4≤n) (hi : n≤6) (h : v≠0) (c : F) :
    IsGreatest (onAnswer (lone_good h) (wire c) (task n .any) (strange n))
      (chance n (if c=0 then (initial n (weight v)).at0 else (initial n (weight v)).atN)) := by
  obtain ⟨t,_,_,e,j,z,_,p⟩ := lone_result lo hi h .any
  have f := (calibrated n .any).atAnswer (lone_good h) (show n=1+(n-2)+1 by omega) (wire c)
  rw [p,promise,code_wire,read] at f
  rcases casesF c with rfl|rfl|rfl
  · rw [if_pos rfl,← e];exact f
  · rw [if_neg one_ne_zero,← j];exact f
  · rw [if_neg (by decide : (2:F)≠0),← z];exact f

end

end Ternary
#print axioms Ternary.prescribed
#print axioms Ternary.first_syndromes
