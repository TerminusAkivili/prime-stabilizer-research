import TernaryReadout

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

theorem grid_neg (m : ℤ) (y : Q → ℂ) (u : L) : grid m y (-u)=grid m y u := by simp [grid]

theorem tag_label {x z : L} (h : area x z=1) (m : ℤ) (y : Q → ℂ) :
    measure (grid m y) m x z=tag m y := by
  obtain ⟨a,b,rfl⟩ := line_onto x
  obtain ⟨c,d,rfl⟩ := line_onto z
  rw [area_one] at h
  rw [line_split a b,line_split c d]
  exact oriented (grid m y) m (grid_neg m y) dx dz _ _ _ _ h

theorem tag_invariant (o : Orbit y y') (m : ℤ) : tag m y'=tag m y := by
  obtain ⟨T,c,hc,rfl⟩ := o
  have e (v) : grid m (c • T.map y) (axisMap T v)=grid m y v := by
    rw [grid,grid,profile_scale hc,profile_move]
  rw [← tag_label ((axis_area T dx dz).trans area_xz),tag,measure,measure,← map_add,← map_nsmul,
    ← map_add,e,e,e,e]

theorem OnGrid.move (h : OnGrid m y) (o : Orbit y y') : OnGrid m y' := by
  obtain ⟨T,c,hc,rfl⟩ := o
  intro p
  obtain ⟨v,rfl⟩ := (axisMap T).surjective p
  rw [grid,profile_scale hc,profile_move]
  exact h _

theorem Readout.tagged (w : Readout a s A) (h : 0<massIndex k s) :
    ∃ x z, Axes k x z ∧ test k s x z=tag (massIndex k s) (A (strange n)) := by
  obtain ⟨x,p⟩ := w.lift dx
  obtain ⟨z,q⟩ := w.lift dz
  have b := p.skew q w.live.ne
  rw [skew_lab,skew_lab] at b
  have g := p.add q
  rw [← map_add,← map_add] at g
  have j := g.add q
  rw [← map_add,← map_add,add_assoc,add_assoc dx,← two_smul ℕ,← two_smul ℕ] at j
  refine ⟨x,z,⟨w.aligned p,w.aligned q,(neg_injective (ch_inj b)).trans area_xz⟩,?_⟩
  rw [test,tag,measure,measure,w.integer q h,w.integer p h,w.integer g h,w.integer j h]

theorem Readout.reward (w : Readout a s A) (h : 0<massIndex k s) (q : Aim) :
    chance n ((Ternary.reward n q).last k s)=
      if accepts q (tag (massIndex k s) (A (strange n))) then
        mass ((sector a s).proj (strange n)) else 0 := by
  obtain ⟨x,z,b,e⟩ := w.tagged h
  rw [a.axesPair w.size b,points,e]
  split_ifs
  · exact mass_score a w.size s
  simp [chance]

theorem dead_reward (k : Fin r → V n) (s : W r) (h : massIndex k s=0) (q : Aim) :
    chance n ((reward n q).last k s)=0 := by
  change chance n (terminalScore q k s)=0
  have e : terminalScore q k s=0 := by
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    simp [points,h]
  simp [e,chance]

end

end Ternary
#print axioms Ternary.tag_invariant
#print axioms Ternary.Readout.reward
