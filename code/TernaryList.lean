import TernaryMain
import AbelBranch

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

variable {y y' : Q → ℂ} {m : ℤ} {A : Op (W n) Q} {a : Good k} {p : L}

open StrangePhase
open StrangeCubic (Three T U Flat Same)
variable {u u' : T}

open StrangeOrbits (Target)
variable {i j : Target}

def direct : Target → Aim
  | .R => .ref
  | .T => .pos
  | .U => .neg

theorem direct_iff (i : Target) : wanted (direct i) y ↔ Orbit y (ket (goal i)) := by
  cases i <;> rfl

theorem wanted_extend {q} (h : wanted q y) (w : Orbit y y') : wanted q y' := by
  cases q with
  | any => exact orbit_equatorial h w
  | ref | pos | neg => exact w.symm.trans h
  | phase => exact Or.imp (fun t => w.symm.trans t) (fun t => w.symm.trans t) h
  | other => exact ⟨orbit_equatorial h.1 w,fun i t => h.2 i (w.trans t)⟩

theorem allowed (lo : 1≤n) (hi : n≤6) {q : Aim}
    (h : Safe A) (y : task n q A) : 0<adaptiveTable n q := by
  have e := (wanted.eqt y).1
  have g := Live.mk h (fun z => e (by rw [z];rfl))
  obtain ⟨u,v,t⟩ := g.fixed_positive (ok:=task n q) (elementary n) (elementary 1) e
    (fun c b => wanted_extend y (Orbit.scale _ b))
  exact t.trans_le ((strange_optimal lo hi q).2.2 ⟨u,v.adaptive,rfl⟩)

def inList (n : ℕ) (i : Target) : Prop := 4≤n ∧ (i=.R ∨ n=6)

theorem positive_entry (lo : 1≤n) (hi : n≤6) (i : Target) :
    0<adaptiveTable n (direct i) ↔ inList n i := by
  interval_cases n <;> cases i <;> norm_num [inList,direct,adaptiveTable] <;> decide

theorem exhaustive (lo : 1≤n) (hi : n≤6) (h : Safe A)
    (g : equatorial (A (strange n))) :
    ∃ i,inList n i ∧ Orbit (A (strange n)) (ket (goal i)) := by
  by_cases z : ∃ i,Orbit (A (strange n)) (ket (goal i))
  · obtain ⟨i,t⟩ := z
    exact ⟨i,(positive_entry lo hi i).mp
      (allowed lo hi (q:=direct i) h ((direct_iff i).mpr t)),t⟩
  push Not at z
  have e := allowed lo hi (q:=.other) h ⟨g,z⟩
  interval_cases n <;> exact (lt_irrefl _ e).elim

def Reaches (n : ℕ) (y : Q → ℂ) := ∃ (A : Op (W n) Q) (c : ℂ),
  Branch 3 A ∧ c≠0 ∧ A (strange n)=c • y

theorem reaches_iff (lo : 1≤n) (hi : n≤6) (i : Target) :
    Reaches n (ket (goal i)) ↔ inList n i := by
  rw [← positive_entry lo hi]
  constructor
  · rintro ⟨A,c,h,hc,t⟩
    apply allowed lo hi h.safe
    apply (direct_iff i).mpr
    rw [t]
    exact (Orbit.scale _ hc).symm
  intro b
  obtain ⟨u,w,e⟩ := (strange_optimal lo hi (direct i)).2.1
  obtain ⟨A,g,j,_⟩ := w.pick (e.symm ▸ b : 0<u (strange n))
  obtain ⟨T,c,n,t⟩ := (direct_iff i).mp j
  refine ⟨_,c⁻¹,(Branch.turn _ T).comp g,inv_ne_zero n,?_⟩
  rw [t,inv_smul_smul₀ n];rfl

end

end Ternary
#print axioms Ternary.exhaustive
#print axioms Ternary.reaches_iff
