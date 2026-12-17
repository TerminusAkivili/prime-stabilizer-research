import AbelNoLocks
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
variable {A : Op X Y} {B : Op Y Z} {u a : Label X} {v b : Label Y} {w : Label Z}

variable {T : Type} [AddCommGroup T] [Fintype T] {J : Type} [Fintype J]
    {p : ℕ} {ok : Op X T → Prop} {a : (X → ℂ) → ℝ}

theorem Schedule.single {F : J → Op X Y} (q : Schedule p F) (j : J) : Branch p (F j) :=
  ⟨J,_,F,q,j,rfl⟩

theorem Branch.safe (b : Branch p A) : Safe A := by
  obtain ⟨_,_,_,q,j,rfl⟩ := b
  exact q.regular.safe j

theorem Branch.comp (b : Branch p B) (a : Branch p A) : Branch p (B.comp A) := by
  obtain ⟨_,_,_,q,j,rfl⟩ := b
  obtain ⟨_,_,_,r,i,rfl⟩ := a
  exact (r.seq q).single (i,j)

theorem Branch.turn (p : ℕ) (L : Clifford X Y) : Branch p L.map.toLinearMap :=
  (Schedule.turn L).single ()

theorem Branch.ident (p : ℕ) (X : Type) [AddCommGroup X] [Fintype X] :
    Branch p (LinearMap.id : Op X X) := Branch.turn _ (.idGate _)

theorem Branch.static {G : Op X T} (g : Branch p G) (u : ok G) :
    Static p ok (fun f => mass (G f)) := by
  obtain ⟨J,m,F,h,j,rfl⟩ := g
  exact ⟨J,m,F,{j},h,by intro k hk;rw [mem_singleton.mp hk];exact u,by simp⟩

theorem Run.pick (h : Run p ok A a) (g : Branch p A) (e : 0<a f) :
    ∃ B : Op X T,Branch p B ∧ ok B ∧ B f≠0 := by
  induction h with
  | quit => exact (lt_irrefl _ e).elim
  | accept B k => exact ⟨B,g,k,fun z => e.ne' ((mass_zero _).mpr z)⟩
  | step A r v ih =>
    by_contra h
    apply e.not_ge
    apply sum_nonpos
    intro i _
    exact le_of_not_gt fun z => h (ih i ((r.single i).comp g) z)

theorem Adaptive.pick (h : Adaptive p ok a) (e : 0<a f) :
    ∃ B : Op X T,Branch p B ∧ ok B ∧ B f≠0 :=
  Run.pick h (Branch.ident _ _) e

theorem Live.fixed_positive {G : Op X T} (g : Live G) (x : Elementary p X) (y : Elementary p T)
    (e : G f≠0) (o : ∀ c : ℂ,c≠0 → ok (c • G)) :
    ∃ a,Static p ok a ∧ 0<a f := by
  obtain ⟨c,n,h⟩ := g.postselect x y
  exact ⟨_,h.static (o _ n),mass_pos (smul_ne_zero n e)⟩

end
end AbelPauli
#print axioms AbelPauli.Adaptive.pick
#print axioms AbelPauli.Live.fixed_positive
