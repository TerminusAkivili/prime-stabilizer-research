import TernaryCompare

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

theorem goal_values (i : Target) :
    profile (ket (goal i)) dz=0 ∧
    profile (ket (goal i)) dx=(goalP i).x ∧
    profile (ket (goal i)) dy=(goalP i).y ∧
    profile (ket (goal i)) dw=(goalP i).z :=
  ⟨ket_clock (goal_unit i),congrArg Three.x (goal_spectrum i),
    congrArg Three.y (goal_spectrum i),congrArg Three.z (goal_spectrum i)⟩

theorem goal_eqt (i : Target) : equatorial (ket (goal i)) := by
  have a := goal_unit i
  refine ⟨ket_ne a,(magic_iff (ket_ne a)).mpr ?_,Clifford.idGate Q,ket_flat a⟩
  intro v n h
  have e := (four_iff _ 1).mp ⟨v,n,h⟩
  obtain ⟨e0,e1,e2,e3⟩ := goal_values i
  rw [e0,e1,e2,e3] at e
  cases i <;> norm_num [goalP] at e

theorem idx_ne (i : Target) : idx i≠0 := by cases i <;> decide
theorem idx_inj : Function.Injective idx := by
  intro i j;cases i <;> cases j <;> decide

theorem tag_goal (a : OnGrid m (ket (goal i))) (z : 0<m) :
    tag m (ket (goal i))=idx i := by
  have b := goal_unit i
  rw [tag_flat a z (ket_clock b) ((a.any z (ket_ne b)).mpr (goal_eqt _)),goal_spectrum]
  cases i <;> norm_num [Cycle3,goalP,StrangeClassify.rotate,Three.mk.injEq,idx]

theorem orbit_tag (a : OnGrid m y) (z : 0<m) (h : y≠0) (i : Target) :
    tag m y=idx i ↔ Orbit y (ket (goal i)) := by
  refine ⟨fun e => ?_,fun r => (tag_invariant r _).symm.trans (tag_goal (a.move r) z)⟩
  have u : tag m y≠0 := e ▸ idx_ne i
  obtain ⟨b,g,t⟩ := ((a.any z h).mp u).flatFrame
  have d := tag_invariant t m
  have w := tag_flat (a.move t) z (ket_clock g) (d ▸ u)
  rw [d,e] at w
  apply t.trans
  apply Orbit.symm
  apply cycle_orbit (goal_unit i) g
  rw [goal_spectrum]
  cases i <;> simp only [idx] at w <;> split_ifs at w <;> first | assumption | contradiction

theorem grid21 (i : Target) : OnGrid 21 (ket (goal i)) := by
  obtain ⟨a,b,c,d⟩ := goal_values i
  intro p
  by_cases n : p=0
  · subst p
    have e : profile (ket (goal i)) 0=1 := by
      rw [profile,visibility,energy,coeff,map_zero,shift_zero,bracket_self,ket_mass (goal_unit i)]
      norm_num
    norm_num [grid,e]
  rcases four_lines p n with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [grid,profile_neg,a,b,c,d] <;> cases i <;> norm_num [goalP]

theorem separate (h : Orbit (ket (goal i)) (ket (goal j))) : i=j :=
  idx_inj ((tag_goal (grid21 i) (by decide)).symm.trans
    ((tag_invariant h 21).symm.trans (tag_goal (grid21 j) (by decide))))

end

end Ternary
#print axioms Ternary.orbit_tag
#print axioms Ternary.separate
