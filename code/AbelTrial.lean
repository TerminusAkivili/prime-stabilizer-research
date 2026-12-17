import AbelSectorCode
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

/-- Success weights of finite adaptive protocols. The map in the index
contains the entire history, before any free terminal correction. -/
inductive Run (p : ℕ) {X T : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup T] [Fintype T] (ok : Op X T → Prop) :
    {Y : Type} → [AddCommGroup Y] → [Fintype Y] → Op X Y → ((X → ℂ) → ℝ) → Prop
  | quit {Y : Type} [AddCommGroup Y] [Fintype Y] (A : Op X Y) : Run p ok A 0
  | accept (A : Op X T) (h : ok A) : Run p ok A (fun f => mass (A f))
  | step {Y Z J : Type} [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z] [Fintype J]
      (A : Op X Y) {F : J → Op Y Z} (m : Schedule p F) {v : J → (X → ℂ) → ℝ}
      (h : ∀ j, Run p ok ((F j).comp A) (v j)) : Run p ok A (fun f => ∑ j,v j f)

def Static (p : ℕ) (ok : Op X T → Prop) (a : (X → ℂ) → ℝ) :=
  ∃ (J : Type) (_ : Fintype J) (F : J → Op X T) (s : Finset J), Schedule p F ∧
    (∀ j ∈ s,ok (F j)) ∧ ∀ f,a f=∑ j ∈ s,mass (F j f)

def Adaptive (p : ℕ) (ok : Op X T → Prop) (a : (X → ℂ) → ℝ) :=
  Run p ok (LinearMap.id : Op X X) a

/-- A permitted nonzero map cannot have a nontrivial forced Pauli at
the output. For an input-dependent task, discard identically dark
success records first. -/
def Unlocked (ok : Op X T → Prop) :=
  ∀ A, Live A → ok A → ∀ v ∈ locks A,v=0

theorem Run.nonneg (h : Run p ok A a) (f : X → ℂ) : 0≤a f := by
  induction h with
  | quit => exact le_rfl
  | accept => exact mass_nonneg _
  | step _ _ _ ih => exact sum_nonneg fun j _ => ih j

theorem Run.dark (h : Run p ok A a) (z : A f=0) : a f=0 := by
  induction h with
  | quit => rfl
  | accept => exact (mass_zero _).mpr z
  | step _ _ _ ih => exact sum_eq_zero fun j _ => ih j (by simp [z])

theorem Run.thin (h : Run p ok A a) (s : Safe A) (o : Unlocked ok)
    (e : Fintype.card X<Fintype.card (checks A)*Fintype.card T) (f : X → ℂ) : a f=0 := by
  induction h with
  | quit => rfl
  | accept A u =>
    by_cases n : A=0
    · exact (mass_zero _).mpr (by rw [n];rfl)
    have l := Live.mk s n
    exact (e.ne (l.clear (o _ l u)).symm).elim
  | step A m _ ih =>
    exact sum_eq_zero fun j _ => ih j ((m.regular.safe j).comp s)
      (e.trans_le (Nat.mul_le_mul_right _ (count_le (checks_le _ _))))

theorem Static.adaptive (h : Static p ok a) : Adaptive p ok a := by
  obtain ⟨J,d,F,s,h,i,e⟩ := h
  have eq : a=fun f => ∑ j,if j ∈ s then mass (F j f) else 0 := by
    funext f;rw [e,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [eq]
  refine Run.step _ (v:=fun j f => if j ∈ s then mass (F j f) else 0) h ?_
  intro j
  by_cases b : j ∈ s
  · simp only [b,if_true,LinearMap.comp_id];exact .accept _ (i j b)
  · simp only [b,if_false];exact .quit _

end
end AbelPauli
#print axioms AbelPauli.Run.thin
#print axioms AbelPauli.Static.adaptive
