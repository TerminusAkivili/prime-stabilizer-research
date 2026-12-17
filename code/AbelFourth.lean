import AbelRandom
import AbelUtility
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

theorem norm_four (f : X → ℂ) : mass f^4 * alpha (pure f) = alpha f := by
  have t := alpha_scale (pure f) (Weyl.amplitude f)
  rwa [pure_same,Weyl.amp_sq,eq_comm] at t

def fourthCost (p : ℕ) : ℝ := p+2*(p:ℝ)^3

variable {H : AddSubgroup (Label X)} {p : ℕ} [Fact p.Prime]
namespace Draw
variable (hp : ∀ x:H,p • x=0)
variable (l : Lift H) (f : X → ℂ)
open PrimeFourier

abbrev SampleSpace (H : AddSubgroup (Label X)) (p : ℕ) := Draw H × ZMod p
def prob (r : SampleSpace H p) : ℝ := mass (branch hp l f r.1 r.2)
def likelihood (r : SampleSpace H p) : ℝ := p * prob hp l f r
def result (r : SampleSpace H p) : X → ℂ := pure (branch hp l f r.1 r.2)

theorem unit (r : SampleSpace H p) : mass (result hp l f r)=1 := pure_mass _

theorem fourth_point (i : Draw H) (s : ZMod p) :
    ∑ u, (‖four ZMod.stdAddChar (row hp l f (i,u)) s‖^2)^2 =
       Fintype.card X * (likelihood hp l f (i,s)^4 * alpha (result hp l f (i,s))) := by
  let v := branch hp l f i s
  simp only [← branch_coeff,norm_mul,Complex.norm_natCast,mul_pow,← mul_sum]
  change ((p:ℝ)^2)^2 * (∑ u, energy v u^2) =
    (Fintype.card X:ℝ) * (((p:ℝ)*mass v)^4 * alpha (pure v))
  rw [mul_pow,mul_assoc,norm_four,alpha]
  field_simp

theorem fourth [Nonempty (Draw H)] (hf : mass f=1) :
    (∑ r, likelihood hp l f r ^4 * alpha (result hp l f r)) ≤
      (Fintype.card (SampleSpace H p):ℝ) * (alpha f + fourthCost p*l.A f) := by
  have t := fourth_sum hp l f hf
  rw [Fintype.sum_prod_type] at t
  conv_lhs at t =>
    arg 2; ext i
    rw [sum_comm]
  simp only [fourth_point,← mul_sum] at t
  apply le_of_mul_le_mul_left _ (show 0<(Fintype.card X:ℝ) by positivity)
  rw [Fintype.sum_prod_type]
  apply t.trans_eq
  simp only [SampleSpace,Fintype.card_prod,ZMod.card,Nat.cast_mul,alpha,fourthCost]
  field_simp

theorem sum_prob (i : Draw H) : ∑ s : ZMod p, prob hp l f (i,s) = mass f :=
  ((mode hp i).sum_comp (fun w => mass ((l.restrict i.below).proj w f))).trans
    ((l.restrict i.below).total f)

theorem le_one (hf : mass f=1) (r : SampleSpace H p) : prob hp l f r ≤ 1 := by
  rw [← hf,← sum_prob hp l f r.1]
  exact single_le_sum (f:=fun s => prob hp l f (r.1,s)) (fun _ _ => mass_nonneg _)
    (mem_univ r.2)

theorem first (hf : mass f=1) :
    ∑ r, likelihood hp l f r = (Fintype.card (SampleSpace H p):ℝ) := by
  rw [Fintype.sum_prod_type]
  simp [likelihood,← mul_sum,sum_prob,hf,SampleSpace,ZMod.card]

theorem save (d : ℕ) {γ : ℝ} (hg : 0<γ) (hf : mass f=1) :
    (∑ r, likelihood hp l f r * saving d γ (result hp l f r)) ≤
      (Fintype.card (SampleSpace H p):ℝ) * saving d γ f := by
  have e (i : Draw H) :
      (∑ s : ZMod p, prob hp l f (i,s) * saving d γ (result hp l f (i,s))) ≤
        saving d γ f := by
    let D := Channel.pause (l.restrict i.below)
    exact ((mode hp i).sum_comp (fun w => D.prob f w * saving d γ (D.out f w))).trans_le
      (D.savings d hg hf)
  rw [Fintype.sum_prod_type]
  simp only [likelihood,mul_assoc,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun i _ => e i))
    (Nat.cast_nonneg _)).trans_eq ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,SampleSpace,Fintype.card_prod,ZMod.card,Nat.cast_mul]
  ring
end Draw

end
end AbelPauli
#print axioms AbelPauli.Draw.fourth
#print axioms AbelPauli.Draw.first
#print axioms AbelPauli.Draw.save
