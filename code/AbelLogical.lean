import AbelPowerMetric
import AbelDecoder
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

theorem onto_average {s : X →+ Y} (hs : Function.Surjective s) (h : Y → ℝ) :
    (Fintype.card Y:ℝ)*(∑ x, h (s x)) = (Fintype.card X:ℝ)*(∑ y,h y) := by
  have a (y : Y) : (∑ x,h (s x+y))=∑ x,h (s x) := by
    obtain ⟨z,rfl⟩ := hs y
    simpa only [Equiv.coe_addRight,map_add] using
      Equiv.sum_comp (Equiv.addRight z) (fun i => h (s i))
  have b (x : X) : (∑ y,h (s x+y))=∑ y,h y := Equiv.sum_comp (Equiv.addLeft _) h
  have t := sum_comm (s:=univ) (t:=univ) (f:=fun x y => h (s x+y))
  simp only [a,b,sum_const,card_univ,nsmul_eq_mul] at t
  exact t.symm

theorem restrict_average (S : AddSubgroup X) (h : Dual S → ℝ) :
    (Fintype.card S:ℝ)*(∑ c,h (restriction S c)) = (Fintype.card X:ℝ)*(∑ v,h v) := by
  have e : Function.Surjective (restriction S) := by
    intro v;obtain ⟨c,k⟩ := extend v
    exact ⟨c,DFunLike.ext _ _ k⟩
  simpa only [AddChar.card_eq] using onto_average e h

theorem lift_energy (S : AddSubgroup X) (z : X) (g : S → ℂ) (a : S) (c : Dual X) :
    energy (push S.subtype z g) (a.val,c) = energy g (a,restriction S c) := by
  have h : pull S.subtype z (shift (a.val,c) (push S.subtype z g)) =
      c z • shift (a, restriction S c) g := by
    funext x
    change c (z+x.val)*push S.subtype z g (z+x.val+a.val) =
      c z*(c x.val*g (x+a))
    rw [AddChar.map_add_eq_mul,add_assoc,show x.val+a.val=S.subtype (x+a) from rfl,
      push_at _ _ Subtype.val_injective,mul_assoc]
  rw [energy,coeff,← bracket_symm,push_adj,h,bracket_scale_left,RCLike.norm_conj,norm_mul,
    RCLike.norm_conj,AddChar.norm_apply,one_mul,energy,coeff,← bracket_symm g,
    RCLike.norm_conj]

theorem off_energy (S : AddSubgroup X) (z : X) (g : S → ℂ) (a : X) (c : Dual X) (ha : a∉S) :
    energy (push S.subtype z g) (a,c)=0 := by
  have h : pull S.subtype z (shift (a,c) (push S.subtype z g)) = 0 := by
    funext x
    change c (z+x.val)*push S.subtype z g (z+x.val+a)=0
    rw [push_off, mul_zero]
    rintro ⟨y,hy⟩
    have e : x.val+a=y.val := add_left_cancel (by rwa [← add_assoc] : z+(x.val+a)=z+y.val)
    exact ha (by simpa [← e] using S.sub_mem y.property x.property)
  rw [energy,coeff,← bracket_symm,push_adj,h]
  simp [bracket]

theorem push_alpha (S : AddSubgroup X) (z : X) (g : S → ℂ) :
    alpha (push S.subtype z g)=alpha g := by
  let h (a : X) := ∑ c : Dual X, energy (push S.subtype z g) (a,c)^2
  have t : ∑ a, h a = ∑ a : S, h a.val := by
    rw [← sum_subtype (univ.filter (fun a => a∈S)) (p:=fun x => x∈S) (F:=inferInstanceAs (Fintype S)) (by simp) h,sum_filter]
    refine sum_congr rfl fun a _ => ?_
    split
    · rfl
    next ha => simp [h,off_energy S z g a _ ha]
  rw [alpha,alpha,Fintype.sum_prod_type,Fintype.sum_prod_type,
    div_eq_div_iff (by positivity) (by positivity),mul_comm _ (Fintype.card S:ℝ)]
  change (Fintype.card S:ℝ)*(∑ a,h a)=_
  rw [t,mul_sum,mul_comm _ (Fintype.card X:ℝ),mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [h,lift_energy]
  exact restrict_average S (fun c => energy g (a,c)^2)

theorem Axis.logical {u : Label X} (a : Axis u) (x : a.Y) (g : a.site → ℂ) :
    alpha (a.encode x g) = alpha g := (a.tr.symm.metric _).trans (push_alpha _ _ _)

end
end AbelPauli
#print axioms AbelPauli.push_alpha
#print axioms AbelPauli.Axis.logical
