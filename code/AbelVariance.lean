import AbelFourth
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

variable {H : AddSubgroup (Label X)}
theorem Lift.A_small (l : Lift H) (hf : mass f=1) : l.A f ≤ 1 := by
  have h := (l.total f).trans hf
  refine le_trans ?_ h.le
  refine sum_le_sum (fun i _ => ?_)
  rw [sq]
  exact mul_le_of_le_one_right (mass_nonneg _) ((single_le_sum
    (f:=fun w => mass (l.proj w f)) (fun _ _ => mass_nonneg _) (mem_univ i)).trans_eq h)

theorem Lift.A_positive (l : Lift H) (hf : mass f=1) :
    1 ≤ (Fintype.card H:ℝ) * l.A f := by
  rw [Lift.A,l.collision]
  simpa [energy,coeff,bracket_self,hf] using single_le_sum (f:=fun i : H => energy f i)
    (fun _ _ => sq_nonneg _) (mem_univ 0)

variable {p : ℕ} [Fact p.Prime]
namespace Draw
variable (hp : ∀ x:H,p • x=0)
variable (l : Lift H) (f : X → ℂ)
open PrimeFourier

theorem second_slice (i : Draw H) :
    (p:ℝ) * ∑ s : ZMod p, (prob hp l f (i,s))^2 =
      ∑ t : ZMod p, energy f (along t i) := by
  let r := l.restrict i.below
  have t := r.collision f
  rw [size hp,← Equiv.sum_comp (mode hp i),
    ← Equiv.sum_comp (circle hp i).toEquiv] at t
  exact t

theorem first_label (hf : mass f=1) :
    (∑ i : Draw H, energy f (lab i)) = Fintype.card H*l.A f - 1 := by
  rw [Lift.A,l.collision,← split_zero (fun x : H => energy f x.val)]
  have e : energy f 0=1 := by simp [energy,coeff,bracket_self,hf]
  rw [AddSubgroup.coe_zero,e,add_sub_cancel_left]

include hp in
theorem second_sum (hf : mass f=1) :
    (∑ i : Draw H, ∑ t : ZMod p, energy f (along t i)) =
      (Fintype.card (Draw H):ℝ) + (p-1:ℝ)*(Fintype.card H*l.A f-1) := by
  rw [sum_comm,← split_zero (fun t : ZMod p => ∑ i : Draw H, energy f (along t i))]
  have e (t : NZ (ZMod p)) :
      (∑ i : Draw H, energy f (along t.val i)) = Fintype.card H*l.A f - 1 := by
    obtain ⟨σ,hσ⟩ := scale_perm hp t.val t.property
    rw [← first_label l f hf]
    simp only [hσ]
    exact σ.sum_comp (fun i => energy f (lab i))
  have n : (Fintype.card (NZ (ZMod p)):ℝ)=p-1 := by
    rw [eq_sub_iff_add_eq,← Nat.cast_add_one,count_nz,ZMod.card]
  have z : energy f 0=1 := by simp [energy,coeff,bracket_self,hf]
  simp only [e,show ∀ i : Draw H, along (0 : ZMod p) i=0 from fun i => by simp [along],
    z,sum_const,card_univ,nsmul_eq_mul,n,mul_one]

theorem variance_exact (hf : mass f=1) :
    (∑ r, (likelihood hp l f r-1)^2) =
      (p:ℝ)*(p-1)*(Fintype.card H*l.A f-1) := by
  have e : (∑ r, likelihood hp l f r ^2) = (p:ℝ)* (Fintype.card (Draw H) +
      ((p:ℝ)-1)*(Fintype.card H*l.A f -1)) := by
    rw [Fintype.sum_prod_type,← second_sum hp l f hf]
    simp only [← second_slice hp l f,likelihood,mul_pow,← mul_sum,sq (p:ℝ),mul_assoc]
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,e,← mul_sum,first hp l f hf,
    one_pow,mul_one,sum_const,card_univ,nsmul_eq_mul,SampleSpace,Fintype.card_prod,
    ZMod.card,Nat.cast_mul]
  ring

theorem variance (hf : mass f=1) :
    (∑ r, (likelihood hp l f r-1)^2) ≤
      (Fintype.card (SampleSpace H p):ℝ) * ((p-1:ℝ) * l.A f) := by
  rw [variance_exact hp l f hf]
  have pp : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ht : (Fintype.card H:ℝ)=Fintype.card (Draw H)+1 := by
    rw [← Nat.cast_add_one];exact_mod_cast (count_nz H).symm
  simp only [SampleSpace,Fintype.card_prod,ZMod.card,Nat.cast_mul]
  rw [ht]
  linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) p)
    (sub_nonneg.mpr pp)) (sub_nonneg.mpr (l.A_small hf))]
end Draw

end
end AbelPauli
#print axioms AbelPauli.Draw.variance_exact
#print axioms AbelPauli.Draw.variance
