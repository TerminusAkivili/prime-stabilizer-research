import TernaryLab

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

theorem Good.iso_group (a : Good k) : group k ≤ perp (group k) := by
  intro u h
  obtain ⟨v,rfl⟩ := (lab n).surjective u
  obtain ⟨x,rfl⟩ := group_iff.mp h
  exact perp_iff.mpr fun i => by rw [area_lin'];simp [a.1 i]

def encode (k : Fin r → V n) : W r →+ group k where
  toFun x := ⟨lab n (lin k x),group_iff.mpr ⟨x,rfl⟩⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

def place (a : Good k) : W r ≃+ group k :=
  AddEquiv.ofBijective (encode k)
    ⟨fun _ _ e => a.2 ((lab n).injective (congrArg Subtype.val e)),
      by rintro ⟨v,y,e⟩;exact ⟨y,Subtype.ext e⟩⟩

@[simp] theorem place_val (a : Good k) (x : W r) :
    ((place a x) : Label (W n))=lab n (lin k x) := rfl

theorem Good.card (a : Good k) : Fintype.card (group k)=3^r :=
  (Fintype.card_congr (place a).toEquiv).symm.trans (cardW r)

def signMap (a : Good k) (s : W r) : Dual (group k) :=
  (frequency _ s).compAddMonoidHom (place a).symm.toAddMonoidHom

@[simp] theorem sign_val (a : Good k) (s x : W r) :
    signMap a s (place a x)=ch (dot x s) := by
  change ch (dot s ((place a).symm (place a x)))=_
  rw [AddEquiv.symm_apply_apply,dot_flip]

theorem sign_bij (a : Good k) : Function.Bijective (signMap a) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by rw [AddChar.card_eq,a.card,cardW]⟩
  intro s t h
  funext i
  have e := DFunLike.congr_fun h (place a (axis i))
  simp only [sign_val,axis_dot] at e
  exact ch_inj e

theorem Good.dual (a : Good k) :
    ∃ d : Fin r → V n,∀ i j,area (k i) (d j)=if i=j then 1 else 0 := by
  have h (j : Fin r) : ∃ w : V n,∀ i,area (k i) w=if i=j then 1 else 0 := by
    obtain ⟨u,e⟩ := offset_onto (group k) (signMap a (axis j))
    obtain ⟨w,rfl⟩ := (lab n).surjective u
    refine ⟨w,fun i => ?_⟩
    have d : skew (lab n w) (lab n (lin k (axis i)))=ch (dot (axis i) (axis j)) :=
      (DFunLike.congr_fun e (place a (axis i))).trans (sign_val ..)
    rw [lin_axis,skew_lab,area_flip (k i) w,neg_neg,axis_dot] at d
    exact ch_inj d
  choose d hd using h
  exact ⟨d,fun i j => hd j i⟩

theorem Good.chart (a : Good k) (m : n=r+1) (b : Axes k x z) :
    Chart k ![x,z] := by
  refine ⟨by omega,a.1,a.dual,?_,?_⟩
  · intro i j;fin_cases j
    · exact b.1 i
    · exact b.2.1 i
  intro i j
  fin_cases i <;> fin_cases j <;> simp [J,area_zero,b.2.2,area_flip x z]
  decide

end

end Ternary
#print axioms Ternary.Good.card
#print axioms Ternary.Good.dual
#print axioms Ternary.Good.chart
