import TernaryChoice

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

variable {v : Node} {gs : List Sym} {es : List Edge} {c : Cover} {D : Objective n} {q : Aim}

theorem check_step (bd : n≤6) (size : 2*n=2*r+l) (m : 2<l)
    (test : checked n r l v gs es c=true)
    (all : ∀ e∈es, Correct D q (r+1) d e.child) : Correct D q r (d+1) v := by
  simp only [checked,Bool.and_eq_true] at test
  obtain ⟨⟨⟨⟨f,g⟩,eh⟩,cv⟩,dp⟩ := test
  have b : FitsFrame n r l v.f := ⟨by omega,size,f⟩
  have ev (e : Edge) (he : e ∈ es) := evaluate b m (List.all_eq_true.mp eh e he) (all e he)
  have fw := pay_eq (andB dp).1
  have aw (s : W r) := pay_eq (allN_get (andB dp).2 (code_lt s))
  refine ⟨b.chart.good,fun s => le_antisymm ?_ ?_,le_antisymm ?_ ?_⟩
  · rw [Objective.adaptive]
    apply Finset.sup_le
    intro w hw
    obtain ⟨e,he,t,p1,p2,_⟩ := reduce D d b g cv s w (in_menu.mp hw)
    change D.branch _ _ _ _ ≤ _
    rw [p2,(ev _ he).2.1,promise,← p1,← aw]
    exact best_ge _ _ he
  · rw [promise,← aw]
    apply best_le
    intro e he
    rw [← (ev _ he).2.1]
    exact D.bound_a (ev _ he).1 d s
  · rw [Objective.fixed]
    apply Finset.sup_le
    intro w hw
    obtain ⟨e,he,_,_,_,p⟩ := reduce D d b g cv 0 w (in_menu.mp hw)
    rw [p,(ev _ he).2.2,← fw]
    exact best_ge q (fun a => a.child.fixed) he
  · rw [← fw]
    apply best_le
    intro e he
    rw [← (ev _ he).2.2]
    exact D.bound_f (ev _ he).1 d

def Compatible (q : Aim) (D : Objective n) : Prop :=
  ∀ {r : ℕ} {v : Node}, n=r+1 → terminal n r v=true →
    ∀ s : W r, D.last (v.f.H n r) s=promise q v s

theorem check_end (a : Compatible q D) (size : n=r+1)
    (ok : terminal n r v=true) : Correct D q r 0 v := by
  have s := a size ok
  simp only [terminal,Bool.and_eq_true] at ok
  obtain ⟨⟨f,_⟩,b⟩ := ok
  refine ⟨(read_chart (by omega) f).good,s,?_⟩
  rw [Objective.fixed,← pay_eq b,sum_read]
  exact sum_congr rfl fun t _ => s t

theorem Verified.sound (a : Compatible q D) (bd : n≤6) (check : Verified n r v)
    (size : n=r+d+1) : Correct D q r d v := by
  induction check generalizing d with
  | final e h =>
    have : d=0 := by omega
    subst d
    exact check_end a e h
  | next dim more h _ ih =>
    obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
    exact check_step bd dim more h (fun e he => ih e he (by omega))

end

end Ternary
#print axioms Ternary.Verified.sound
