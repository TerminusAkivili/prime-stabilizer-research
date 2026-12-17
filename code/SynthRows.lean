import SynthPhysical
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

open Weyl (Register)
open AllOutcomes (NormalTest)
open FieldReturn (multipliers coordinates)

def Selectable (s : Bench p) (t : Y → ℂ) (all : Bool) :=
  ∃ (n : ℕ) (c : Register p n → ℂ),c≠0 ∧ Protocol s c t all

theorem selectable_iff (θ₀ : s.Θ) (e : Elementary p Y) :
    Selectable s t all ↔ Choose s t all := by
  unfold Selectable Choose
  simp_rw [protocol_iff θ₀ e]

theorem FieldModel.postselected (h : FieldModel s L) (e : Elementary p X)
    (d : Elementary p Y) (n : c≠0) (u : t a₀=1) :
    (Protocol s c t false ↔ ∀ a,t a∈multipliers (coordinates L c)) ∧
    (Protocol s (fun _ : Unit => 1) t false ↔ ∀ a,t a∈L) ∧
    (∀ k : ℕ,(∃ c : Register p k → ℂ,c≠0 ∧ Protocol s c t false) ↔ DegreeAtMost L t (p^k)) ∧
    (Selectable s t false ↔ ∀ a,IsAlgebraic L (t a)) := by
  simp_rw [protocol_iff h.test.choose d,selectable_iff h.test.choose d]
  exact ⟨h.fixed e d n u,h.none d u,h.degree d u,h.algebraic d u⟩

theorem FieldModel.normal_necessary (h : FieldModel s (K p))
    (e : Elementary p X) (n : c≠0) (u : t a₀=1) (q : Protocol s c t true) :
    NormalTest (K p) c t := by
  obtain ⟨θ,b⟩ := h.test
  obtain ⟨_,I,i,F,D,h,w,k⟩ := q
  have g : Produce s c t true := ⟨I,i,F,D,h.raw.net,w,k⟩
  exact g.normal n u θ e le_rfl b

theorem FieldModel.specified (h : FieldModel s (K p)) (a : Deaconu p)
    (e : Elementary p X) (d : Elementary p Y) (n : c≠0) (u : t a₀=1) :
    Protocol s c t true ↔ NormalTest (K p) c t :=
  (protocol_iff h.test.choose d).trans (h.full a e d n u)

def Rows (s : Bench p) (t : Y → ℂ) :=
    (Protocol s (fun _ : Unit => 1) t false ↔ ∀ i,t i∈K p) ∧
    (Selectable s t false ↔ ∀ i,IsAlgebraic ℚ (t i)) ∧ (Selectable s t true ↔ Joint t)

theorem FieldModel.rows (h : FieldModel s (K p)) (a : Deaconu p)
    (d : Elementary p Y) (u : t a₀=1) : Rows s t := by
  unfold Rows
  simp_rw [protocol_iff h.test.choose d,selectable_iff h.test.choose d]
  exact h.summary a d u

theorem universal_rows [Nontrivial X] (e : Elementary p X) (a : Deaconu p)
    (d : Elementary p Y) (u : t a₀=1) : Rows (universal e) t :=
  (univ_field e).rows a d u

theorem known_rows (e : Elementary p X) (m : mass f=1) (g : ¬Ray f) (h : Over (K p) f)
    (a : Deaconu p) (d : Elementary p Y) (u : t a₀=1) : Rows (known e m g) t :=
  (known_base e m g h).rows a d u

theorem known_ratios (e : Elementary p X) (m : mass f=1) (g : ¬Ray f) {i : X} (b : f i≠0)
    (d : Elementary p Y) (u : t a₀=1) :
    (Protocol (known e m g) (fun _ : Unit => 1) t false ↔ ∀ a,t a∈sourceField p f i) ∧
    (Selectable (known e m g) t false ↔ ∀ a,IsAlgebraic (sourceField p f i) (t a)) := by
  have h := known_field e m g b
  rw [protocol_iff h.test.choose d,selectable_iff h.test.choose d]
  exact ⟨h.none d u,h.algebraic d u⟩

theorem cubic_field (p : ℕ) [Fact p.Prime] : FieldModel (cubes p) (K p) :=
  ⟨over_base _,le_rfl,(),cubic_defined p⟩

omit [Fintype X] [AddCommGroup X] in
theorem source_pivot (p : ℕ) [Fact p.Prime] {i j : X} (b : f i≠0) (a : f j≠0) :
    sourceField p f i=sourceField p f j :=
  le_antisymm (source_minimal (source_le _ _ _) (source_over _ a))
    (source_minimal (source_le _ _ _) (source_over _ b))

open AllOutcomes (Space operators operator_integral)

omit [AddCommGroup X] in
theorem polynomial_squares (p : ℕ) [Fact p.Prime] [Nonempty X] {A : End ℂ (Space X)}
    (h : A ∈ operators (K p) X) :
    ∃ (N : ℕ) (_ : 0 < N) (I : Type) (_ : Fintype I) (q : I → Polynomial ℚ),
      (N : End ℂ (Space X)) - A = ∑ i, (Polynomial.aeval A (q i))^2 :=
  Slack.polynomial_squares A (operator_integral (K p) h)

end
end Synthesis
#print axioms Synthesis.FieldModel.postselected
#print axioms Synthesis.FieldModel.specified
#print axioms Synthesis.FieldModel.normal_necessary
#print axioms Synthesis.universal_rows
#print axioms Synthesis.known_rows
#print axioms Synthesis.known_ratios
#print axioms Synthesis.polynomial_squares
