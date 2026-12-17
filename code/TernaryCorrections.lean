import TernaryPhaseGate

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

theorem cyclic_shift (u : T) :
    Orbit (ket u) (ket (StrangeClassify.rotate u)) := by
  have e : (Clifford.pulse (wire 1,(0:Dual Q))).map (ket u)=
      ket (StrangeClassify.rotate u) := by
    have b (i : F) : shift (wire 1,(0:Dual Q)) (ket u) (wire i)=ket u (wire (i+1)) := by
      simp [shift]
    change shift _ _=_
    apply ket_ext <;> rw [b] <;> rfl
  rw [← e];exact Orbit.gate _ _

theorem swap_wire (u : T) :
    Orbit (ket u) (ket (StrangeClassify.reflect u)) := by
  have e : (Clifford.rename (AddEquiv.neg Q)).map (ket u)=
      ket (StrangeClassify.reflect u) := ket_ext rfl rfl rfl
  rw [← e];exact Orbit.gate _ _

theorem perm_orbit (h : Same u u') : Orbit (ket u) (ket u') := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Orbit.refl _
  · exact cyclic_shift u
  · exact (cyclic_shift u).trans (cyclic_shift _)
  · exact swap_wire u
  · exact (swap_wire u).trans (cyclic_shift _)
  · exact ((swap_wire u).trans (cyclic_shift _)).trans (cyclic_shift _)

theorem turns (u : T) (i : ℕ) : Orbit (ket u) (ket (StrangeClassify.turn u i)) := by
  unfold StrangeClassify.turn
  split_ifs
  · exact Orbit.refl _
  · exact quad_orbit _
  exact (quad_orbit _).trans (quad_orbit _)

theorem correction (e : StrangeClassify.correction u u') :
    Orbit (ket u) (ket u') := by
  obtain ⟨i,w,g,j,_,h,b,_,rfl⟩ := e
  exact ((turns u i).trans (perm_orbit h)).trans (clock_orbit w g (StrangeLift.nozero b) j)

theorem classify_flat (a : Flat u) (b : Flat u') (h : Same (StrangeCubic.spec u) (StrangeCubic.spec u')) :
    Orbit (ket u) (ket u') ∨ Orbit (ket (StrangeClassify.flip u)) (ket u') :=
  (StrangeClassify.classification a b h).imp correction correction

def Cycle3 {M : Type} (a b : Three M) :=
  b=a ∨ b=StrangeClassify.rotate a ∨ b=StrangeClassify.rotate (StrangeClassify.rotate a)

theorem profile_roll (a : Flat u) :
    tripleP (ket (StrangeClassify.quadGate u))=StrangeClassify.rotate (tripleP (ket u)) := by
  rw [tripleP_eq (StrangeClassify.flat_quad a),tripleP_eq a,StrangeClassify.quad_spec];rfl

theorem ordered_orbit (a : Flat u) (b : Flat u') (h : tripleP (ket u)=tripleP (ket u')) :
    Orbit (ket u) (ket u') := by
  obtain ⟨w,c,j,e,hc,_,rfl⟩ := StrangeLift.ordered a b (tripleP_inj a b h)
  exact (perm_orbit e).trans (clock_orbit w c (StrangeLift.nozero hc) j)

theorem cycle_orbit (a : Flat u) (b : Flat u') (h : Cycle3 (tripleP (ket u)) (tripleP (ket u'))) :
    Orbit (ket u) (ket u') := by
  rcases h with h|h|h
  · exact ordered_orbit a b h.symm
  · rw [← profile_roll a] at h
    exact (quad_orbit _).trans (ordered_orbit (StrangeClassify.flat_quad a) b h.symm)
  rw [← profile_roll a,← profile_roll (StrangeClassify.flat_quad a)] at h
  exact ((quad_orbit _).trans (quad_orbit _)).trans
    (ordered_orbit (StrangeClassify.flat_quad (StrangeClassify.flat_quad a)) b h.symm)

end

end Ternary
#print axioms Ternary.classify_flat
#print axioms Ternary.cycle_orbit
