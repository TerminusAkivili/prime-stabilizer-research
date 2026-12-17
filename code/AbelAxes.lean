import AbelMoyal
import AbelRead
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

abbrev NZ (G : Type) [Zero G] := {x : G // x ≠ 0}

theorem split_zero [DecidableEq X] {B : Type} [AddCommMonoid B] (u : X → B) :
    u 0 + ∑ i : NZ X, u i = ∑ x, u x := by
  have s : ∀ x:X, x∈(univ.erase (0:X)) ↔ x≠0 := by simp
  rw [← Finset.sum_subtype _ s u]
  exact add_sum_erase _ _ (mem_univ _)

theorem count_nz (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X] :
    Fintype.card (NZ X)+1 = Fintype.card X := by
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one,add_comm] using
    split_zero (fun _ : X => (1:ℕ))

variable {p : ℕ} [Fact p.Prime] {H : AddSubgroup (Label X)}
abbrev Draw (H : AddSubgroup (Label X)) := NZ H

namespace Draw

abbrev lab (i : Draw H) : Label X := i.val.val
abbrev K (i : Draw H) := AddSubgroup.zmultiples (lab i)
abbrev below (i : Draw H) : K i ≤ H := AddSubgroup.zmultiples_le.mpr i.val.property
abbrev along (t : ZMod p) (i : Draw H) : Label X := t.val • lab i
def meets (i : Draw H) (u : Label X) : ℝ := if skew u (lab i) = 1 then 1 else 0

omit [Fintype X] in
theorem nonzero (i : Draw H) : lab i ≠ 0 := fun e => i.property (Subtype.ext e)

omit [Fintype X] in
theorem prime_order (hp : ∀ x:H,p • x=0) (i : Draw H) :
    addOrderOf (lab i)=p :=
  addOrderOf_eq_prime (congrArg Subtype.val (hp i.val)) (nonzero i)

theorem size (hp : ∀ x:H,p • x=0) (i : Draw H) : Fintype.card (K i)=p :=
  Fintype.card_zmultiples.trans (prime_order hp i)

theorem cut (H : AddSubgroup (Label X)) (u : Label X) :
    1 + ∑ i : Draw H, skew u (lab i) =
      (Fintype.card (Draw H) + 1:ℂ) * mask H u := by
  rw [← Nat.cast_add_one,show Fintype.card (Draw H)+1=Fintype.card H from count_nz H,
    ← mask_sum]
  simpa only [AddSubgroup.coe_zero,AddChar.map_zero_eq_one] using
    split_zero (fun x : H => skew u x.val)

omit [Fintype X] [Fact p.Prime] in
theorem axis_shift (i : Draw H) (u : Label X) (t : ZMod p) :
    meets i (u+along t i)=meets i u := by
  have e : skew (along t i) (lab i) = 1 := by
    rw [skew_sym,along,AddChar.map_nsmul_eq_pow,skew_self,one_pow]
  simp only [meets,skew_hom,e,mul_one]

theorem incidence (hp : ∀ x:H,p • x=0) (u : Label X) :
    (p:ℝ)*(∑ i : Draw H, (meets i u)^2) ≤ Fintype.card (Draw H) +
      (p:ℝ)*Fintype.card (Draw H)*mask H u := by
  by_cases hu : u ∈ perp H
  · have m (i : Draw H) : meets i u=1 := if_pos ((mem_perp.mp hu) _ i.val.property)
    simp only [m,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,mask,if_pos hu]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  let c := (skew u).compAddMonoidHom H.subtype
  have nc : c≠0 := by
    intro e; apply hu
    rw [mem_perp];intro v hv
    exact (AddChar.eq_zero_iff.mp e) ⟨v,hv⟩
  have ord : addOrderOf ((0,c) : Label H) = p :=
    addOrderOf_eq_prime (Prod.ext (smul_zero _) (char_power hp _))
      (fun e => nc (congrArg Prod.snd e))
  have co := clock_order (u:=((0,c) : Label H)) (by rw [ord];exact Fact.out) rfl
  rw [ord] at co
  have co' : (p:ℝ)*Fintype.card (silence c) = Fintype.card H := by exact_mod_cast co
  have sum : 1 + ∑ i : Draw H, (meets i u)^2 = (Fintype.card (silence c):ℝ) := by
    let d (x : H) : ℝ := if x∈silence c then 1 else 0
    have a : ∑ x, d x = (Fintype.card (silence c):ℝ) := by
      unfold d; rw [← sum_filter,sum_subtype _ (p:=fun x => x∈silence c) (F:=inferInstanceAs (Fintype (silence c))) (by simp)]
      simp
    have z : d 0=1 := if_pos (AddSubgroup.zero_mem _)
    have e (i : Draw H) : d i.val = (meets i u)^2 := by
      unfold d meets
      split
      · next h => rw [if_pos (show skew u (lab i)=1 from h),one_pow]
      next h => rw [if_neg (show skew u (lab i)≠1 from h),zero_pow (by decide : 2≠0)]
    rw [← a,← split_zero d,z]
    exact congrArg (1+·) (sum_congr rfl (fun i _ => (e i).symm))
  rw [← sum,← count_nz H,Nat.cast_add_one] at co'
  rw [mask,if_neg hu,mul_zero,add_zero]
  have a : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).pos
  change _ = (Fintype.card (Draw H):ℝ) + 1 at co'
  linarith
end Draw

end
end AbelPauli
#print axioms AbelPauli.Draw.incidence
