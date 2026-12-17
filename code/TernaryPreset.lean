import TernaryThreshold
import AbelFirst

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

theorem Good.room (a : Good k) (b : r<n) : (menu k).Nonempty := by
  have z : group k<perp (group k) := by
    apply lt_of_le_of_ne a.iso_group
    intro e
    have h := perp_size (group k)
    rw [← e,a.card,cardW,← sq] at h
    have t := Nat.pow_lt_pow_right (by decide : 1<3) b
    exact (pow_lt_pow_left₀ t (by positivity) (by decide : 2≠0)).ne h
  obtain ⟨u,hu,nu⟩ := show ∃ u,u∈perp (group k) ∧ u∉group k from by
    by_contra! h;exact z.not_ge (fun _ => h _)
  obtain ⟨v,rfl⟩ := (lab n).surjective u
  exact ⟨v,in_menu.mpr ⟨perp_iff.mp hu,mt group_iff.mpr nu⟩⟩

theorem Calibrated.basedUpper (c : Calibrated D f ok) {u : (W n → ℂ) → ℝ}
    (a : Static 3 (Based K ok) u) (p : Good k) (m : n=r+d+1) (z : group k≤K) :
    u f≤chance n (D.fixed d k) := by
  rcases a.sectors (Based.clear K c.clear) with e|⟨J,i,x,⟨A,_,⟨e,_⟩,b⟩,q⟩
  · rw [e];exact chance_nn _ _
  have l : group k≤J := z.trans (e.trans_eq b)
  clear z
  induction d generalizing r with
  | zero =>
    have e := quota p (by omega) x.le l
    rw [← e] at q
    rw [Objective.fixed,chance_sum]
    exact q (resolution p) f _ (fun _ => chance_nn _ _)
      (fun s A g _ => c.upper p (by omega) s A ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.2⟩)
  | succ d ih =>
    have ne : group k≠J := by
      intro y
      rw [← y] at x
      have := rank_end p x
      omega
    obtain ⟨v,b,w⟩ := advance i (lt_of_le_of_ne l ne)
    exact (ih (p.next b) (by omega) w).trans (chance_mono (D.bound_f b _))

theorem Calibrated.basedLower (c : Calibrated D f ok) (a : Good k) (m : n=r+d+1) (z : K≤group k) :
    ∃ u,Static 3 (Based K ok) u ∧ chance n (D.fixed d k)≤u f := by
  induction d generalizing r with
  | zero =>
    obtain ⟨u,p,h⟩ := (a.schedule (by omega)).fixed (resolution a) (Based K ok)
    refine ⟨u,p,?_⟩
    rw [Objective.fixed,chance_sum]
    apply h
    intro i
    exact (c.lower a (by omega) i).imp_right fun ⟨g,t⟩ =>
      ⟨fun A u v w => ⟨z.trans w.ge,g A u v w⟩,t⟩
  | succ d ih =>
    rw [Objective.fixed]
    obtain ⟨v,b,e⟩ := exists_mem_eq_sup (menu k) (a.room (by omega))
      (fun v => D.fixed d (sn k v))
    rw [e]
    exact ih (a.next (in_menu.mp b)) (by omega) (z.trans (group_mono k v))

theorem Calibrated.staticUpper (c : Calibrated D f ok) {u : (W n → ℂ) → ℝ}
    (a : Static 3 ok u) (p : Good k) (m : n=r+d+1) (z : group k=⊥) :
    u f≤chance n (D.fixed d k) :=
  c.basedUpper (a.weaken (ok':=Based ⊥ ok) fun _ g => ⟨bot_le,g⟩) p m z.le

theorem Calibrated.staticLower (c : Calibrated D f ok) (a : Good k) (m : n=r+d+1) :
    ∃ u,Static 3 ok u ∧ chance n (D.fixed d k)≤u f := by
  obtain ⟨u,h,t⟩ := c.basedLower a m bot_le
  exact ⟨_,h.weaken fun _ e => e.2,t⟩

end

end Ternary
#print axioms Ternary.Calibrated.staticUpper
#print axioms Ternary.Calibrated.staticLower
