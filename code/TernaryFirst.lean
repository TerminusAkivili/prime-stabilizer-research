import TernaryWeight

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

variable {D : Objective n} {ok : Op (W n) (W 1) → Prop}

theorem askGroup (a : Good k) : Schedule 3 (fun s => (sector a s).proj) := by
  simp only [sector_proj]
  exact (Schedule.measure (p:=3) (standard a)).reindex (Equiv.ofBijective _ (sign_bij a))

def fixedAfter (a : Good k) (ok : Op (W n) Q → Prop) (f : W n → ℂ) : Set ℝ :=
  {w | ∃ u,Preset 3 (sector a) ok u ∧ u f=w}

def onAnswer (a : Good k) (s : W r) (ok : Op (W n) Q → Prop) (f : W n → ℂ) : Set ℝ :=
  {w | ∃ u,Run 3 ok (sector a s).proj u ∧ u f=w}

def feedbackAfter (a : Good k) (ok : Op (W n) Q → Prop) (f : W n → ℂ) : Set ℝ :=
  {w | ∃ u : W r → (W n → ℂ) → ℝ,
    (∀ s,Run 3 ok (sector a s).proj (u s)) ∧ ∑ s,u s f=w}

theorem after_fixed {a : Good k} {w : ℝ} (h : w∈fixedAfter a ok f) : w∈fixedChances ok f := by
  obtain ⟨u,t,e⟩ := h
  exact ⟨u,(t.based (resolution a) (askGroup a)).weaken fun _ b => b.2,e⟩

theorem after_adaptive {a : Good k} {w : ℝ} (h : w∈feedbackAfter a ok f) : w∈adaptiveChances ok f := by
  obtain ⟨u,t,e⟩ := h
  exact ⟨_,.step _ (v:=u) (askGroup a) (fun s => by rw [LinearMap.comp_id];exact t s),e⟩

theorem Calibrated.fixedFirst (c : Calibrated D f ok) (a : Good k) (m : n=r+d+1) :
    IsGreatest (fixedAfter a ok f) (chance n (D.fixed d k)) := by
  have b {w} (t : w∈fixedAfter a ok f) : w≤chance n (D.fixed d k) := by
    obtain ⟨u,h,rfl⟩ := t
    exact c.basedUpper (h.based (resolution a) (askGroup a)) a m le_rfl
  refine ⟨?_,fun _ => b⟩
  obtain ⟨u,h,t⟩ := c.basedLower a m le_rfl
  have z := h.start (resolution a)
  exact ⟨u,z,le_antisymm (b ⟨u,z,rfl⟩) t⟩

theorem Calibrated.atAnswer (c : Calibrated D f ok) (a : Good k) (m : n=r+d+1) (s : W r) :
    IsGreatest (onAnswer a s ok f) (chance n (D.adaptive d k s)) := by
  let t := sector a s
  have j : Factor t.proj t.proj 1 := by
    intro g b;rw [t.adjoint,t.fix];simp
  have l {u} (h : Run 3 ok t.proj u) : u f≤chance n (D.adaptive d k s) := by
    simpa only [one_mul] using c.barrier.run h t.leg ⟨_,_,_,_,a,m,rfl,rfl⟩ t.fix t.leg_check
      one_pos j
  obtain ⟨u,h,e⟩ := c.feedbackLower a m s
  refine ⟨⟨_,h,le_antisymm (l h) e⟩,?_⟩
  rintro w ⟨_,q,rfl⟩;exact l q

theorem Calibrated.feedbackFirst (c : Calibrated D f ok) (a : Good k) (m : n=r+d+1) :
    IsGreatest (feedbackAfter a ok f) (chance n (∑ s,D.adaptive d k s)) := by
  rw [chance_sum]
  constructor
  · choose u g t using fun s => (c.atAnswer a m s).1
    exact ⟨u,g,sum_congr rfl fun i _ => t i⟩
  rintro w ⟨u,g,rfl⟩
  exact sum_le_sum fun i _ => (c.atAnswer a m i).2 ⟨_,g i,rfl⟩

end

end Ternary
#print axioms Ternary.after_adaptive
#print axioms Ternary.Calibrated.fixedFirst
#print axioms Ternary.Calibrated.feedbackFirst
