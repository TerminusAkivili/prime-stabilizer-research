import AbelBarrier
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

variable {I : Type} [Fintype I] {s : Code X} {t : I → Code X} {F : J → Op X Y}
    {K : AddSubgroup (Label X)} {D : Finset J} {c : ℝ}

def lit (F : J → Op X Y) := univ.filter fun j => F j≠0

omit [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] in
theorem lit_iff (j : J) : j ∈ lit F ↔ F j≠0 := by simp [lit]

omit [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] in
theorem sum_lit {u : J → ℝ} (e : ∀ j,F j=0 → u j=0) :
    ∑ j ∈ lit F,u j=∑ j,u j :=
  sum_subset (subset_univ _) fun j _ h => e j (not_not.mp (mt (lit_iff _).mpr h))

theorem Regular.first (h : Live A) (m : s.supports A)
    (d : Factor A s.proj c) {G : J → Op Y Z} (q : Regular G) :
    ∃ K, s.group≤K ∧ K≤perp K ∧
      Ensemble s (fun j => (G j).comp A) (lit (fun j => (G j).comp A)) K c := by
  let U := fun j => (G j).comp A
  have tc (g : X → ℂ) : ∑ j ∈ lit U,mass (U j g)=c*mass (s.proj g) := by
    rw [sum_lit (fun j e => (mass_zero _).mpr (by rw [e];rfl))]
    exact (q.balanced.total (A g)).trans (s.factor _ d _)
  have ne : ∃ i,U i≠0 := by
    by_contra! z
    apply h.ne
    apply LinearMap.ext;intro g
    apply (mass_zero _).mp
    rw [s.factor _ d,← tc]
    exact sum_eq_zero fun j _ => (mass_zero _).mpr (by rw [z];rfl)
  obtain ⟨i,ni⟩ := ne
  have a (j) (hj : j ∈ lit U) : Live (U j) :=
    ⟨(q.safe j).comp h.safe,(lit_iff _).mp hj⟩
  exact ⟨checks (U i),(s.forces m).trans (checks_le A (G i)),(a i ((lit_iff _).mpr ni)).iso,
    a,fun j hj => (q.parallel.after q.safe h.safe).checks_eq (i:=j) (j:=i) ((lit_iff (F:=U) j).mp hj) ni,
    fun j _ g => congrArg (G j) (m g),tc⟩

theorem Code.empty (h : s.group=⊥) : s.proj=LinearMap.id := by
  apply LinearMap.ext;intro g
  apply s.sign.fixes
  intro u
  have a : u=0 := Subtype.ext (show u.val=0 from (show u.val∈(⊥:AddSubgroup (Label X)) by
    rw [← h];exact u.property))
  rw [a,Lift.phase,s.sign.zero];simp

theorem Code.start (h : s.group=⊥) :
    Live (LinearMap.id : Op X X) ∧ s.supports (LinearMap.id : Op X X) ∧
    checks (LinearMap.id : Op X X)=s.group ∧ Factor LinearMap.id s.proj 1 := by
  rw [← Code.empty h]
  exact ⟨s.leg,s.fix,s.leg_check,by intro f g; rw [s.adjoint,s.fix];simp⟩

end
end AbelPauli
#print axioms AbelPauli.Regular.first
#print axioms AbelPauli.Code.start
