import AbelPartial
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

abbrev Records (X : Type) [AddCommGroup X] [Fintype X] :=
  {Y : Type} → [AddCommGroup Y] → [Fintype Y] →
    Op X Y → (ℕ → (X → ℂ) → ℝ) → Prop

def byDepth (a : (X → ℂ) → ℝ) : ℕ → (X → ℂ) → ℝ
  | 0 => 0
  | _+1 => a

def nextDepth (b : J → ℕ → (X → ℂ) → ℝ) : ℕ → (X → ℂ) → ℝ
  | 0 => 0
  | n+1 => fun f => ∑ j,b j n f

/-- A single unfolding of a possibly infinite, finitely branching instrument.
The entries are the cumulative probabilities of accepted records by depth. -/
inductive Reveal (p : ℕ) {X T : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup T] [Fintype T] (ok : Op X T → Prop) (K : Records X) :
    {Y : Type} → [AddCommGroup Y] → [Fintype Y] →
    Op X Y → (ℕ → (X → ℂ) → ℝ) → Prop
  | quit {Y : Type} [AddCommGroup Y] [Fintype Y] (A : Op X Y) : Reveal p ok K A 0
  | accept (A : Op X T) (h : ok A) : Reveal p ok K A (byDepth fun f => mass (A f))
  | step {Y Z J : Type} [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z] [Fintype J]
      (A : Op X Y) {F : J → Op Y Z} (m : Schedule p F) {v : J → ℕ → (X → ℂ) → ℝ}
      (h : ∀ j, K ((F j).comp A) (v j)) : Reveal p ok K A (nextDepth v)

def Closed (p : ℕ) (ok : Op X T → Prop) (K : Records X) : Prop :=
  ∀ {Y : Type} [AddCommGroup Y] [Fintype Y] (A : Op X Y) v,K A v → Reveal p ok K A v

def Stream (p : ℕ) (ok : Op X T → Prop) (A : Op X Y) (v : ℕ → (X → ℂ) → ℝ) :=
  ∃ K : Records X,Closed p ok K ∧ K A v

def eventual (v : ℕ → (X → ℂ) → ℝ) (f : X → ℂ) := sSup (Set.range (fun n => v n f))

theorem Run.bound (h : Run p ok A a) (f : X → ℂ) : a f≤mass (A f) := by
  induction h with
  | quit => exact mass_nonneg _
  | accept => exact le_rfl
  | step A m _ ih => exact (sum_le_sum (fun j _ => ih j)).trans_eq (m.regular.balanced.total _)

variable {v' : ℕ → (X → ℂ) → ℝ} {K : Records X}

theorem Reveal.start (h : Reveal p ok K A v') (f : X → ℂ) : v' 0 f=0 := by
  cases h <;> rfl

theorem Closed.cut (h : Closed p ok K) (w : K A v') (n : ℕ) :
    Run p ok A (v' n) ∧ v' n≤v' (n+1) := by
  induction n generalizing Y v' with
  | zero =>
    cases h A v' w with
    | quit A => exact ⟨.quit A,le_rfl⟩
    | accept A => exact ⟨.quit A,fun _ => mass_nonneg _⟩
    | step A _ g =>
      refine ⟨.quit A,fun f => sum_nonneg fun j _ => ?_⟩
      have z := h _ _ (g j)
      exact (z.start f).ge
  | succ n ih =>
    cases h A v' w with
    | quit A => exact ⟨.quit A,le_rfl⟩
    | accept A m => exact ⟨.accept A m,le_rfl⟩
    | step A m g =>
      exact ⟨.step A m fun j => (ih (g j)).1,fun f => sum_le_sum fun j _ => (ih (g j)).2 f⟩

theorem Stream.cut (h : Stream p ok A v') (n : ℕ) : Run p ok A (v' n) := by
  obtain ⟨_,c,t⟩ := h;exact (c.cut t n).1

theorem Stream.limit (h : Stream p ok A v') (f : X → ℂ) :
    Filter.Tendsto (fun n => v' n f) Filter.atTop (nhds (eventual v' f)) := by
  obtain ⟨_,c,t⟩ := h
  have b : BddAbove (Set.range fun n => v' n f) :=
    ⟨_,by rintro _ ⟨n,rfl⟩;exact (c.cut t n).1.bound f⟩
  exact tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => (c.cut t n).2 f) b

theorem Stream.bound (h : Stream p ok A v') {b : ℝ}
    (u : ∀ a,Run p ok A a → a f≤b) : eventual v' f≤b :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨n,rfl⟩;exact u _ (h.cut n))

end
end AbelPauli
#print axioms AbelPauli.Closed.cut
#print axioms AbelPauli.Stream.limit
#print axioms AbelPauli.Stream.bound
