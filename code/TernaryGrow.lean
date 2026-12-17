import TernaryChecks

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

theorem start_good (k : Fin 0 → V n) : Good k :=
  ⟨fun i => Fin.elim0 i,fun _ _ _ => Subsingleton.elim ..⟩

theorem start_group (k : Fin 0 → V n) : group k=⊥ := by
  apply eq_bot_iff.mpr
  rintro u ⟨x,rfl⟩
  change lab n (lin k x)=0
  simp [lin_apply]

theorem group_mono (k : Fin r → V n) (v : V n) : group k≤group (sn k v) := by
  rintro u ⟨y,rfl⟩
  exact group_iff.mpr ⟨sn y 0,by simp [lin_sn]⟩

theorem group_strict (a : Ahead k v) : group k<group (sn k v) := by
  refine lt_iff_le_not_ge.mpr ⟨group_mono k v,fun e => a.2 (group_iff.mp (e ?_))⟩
  simpa using row_mem (sn k v) (Fin.last r)

theorem group_sn (h : group k≤K) (b : lab n v∈K) : group (sn k v)≤K := by
  rintro u ⟨y,rfl⟩
  obtain ⟨y,c,rfl⟩ := sn_onto y
  change lab n (lin (sn k v) (sn y c))∈K
  rw [lin_sn,map_add]
  refine K.add_mem (h (group_iff.mpr ⟨y,rfl⟩)) ?_
  rw [show c • v=c.val • v by
    rw [← Nat.cast_smul_eq_nsmul F,ZMod.natCast_zmod_val],map_nsmul]
  exact K.nsmul_mem b _

theorem advance (b : K≤perp K) (l : group k<K) :
    ∃ v,Ahead k v ∧ group (sn k v)≤K := by
  obtain ⟨u,hu,nu⟩ := show ∃ u,u∈K ∧ u∉group k from by
    by_contra! h;exact l.not_ge (fun _ => h _)
  obtain ⟨v,rfl⟩ := (lab n).surjective u
  refine ⟨v,⟨perp_iff.mp ?_,mt group_iff.mpr nu⟩,group_sn l.le hu⟩
  exact fun w hw => b hu w (l.le hw)

theorem width (a : Good k) (m : n=r+1) :
    Fintype.card (group k)*Fintype.card (W 1)=Fintype.card (W n) := by
  rw [a.card,cardW,cardW,m,pow_one,pow_succ]

theorem Good.schedule (a : Good k) (m : n=r+1) :
    Decodable 3 (W 1) (group k) := decodable (elementary n) (elementary 1)
      a.iso_group (width a m)

theorem Good.axesPair (a : Good k) (m : n=r+1) (b : Axes k x z) (q : Aim) (s : W r) :
    (reward n q).last k s=points q k s x z :=
  terminal_chart (a.chart m b) q s

end

end Ternary
#print axioms Ternary.advance
#print axioms Ternary.Good.schedule
