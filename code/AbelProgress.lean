import AbelBins
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
open Stopping
variable {H : AddSubgroup (Label X)} {p : ℕ} [Fact p.Prime]
variable (l : Lift H) (f : X → ℂ)

def Lift.stage (y : ℝ) : State := ⟨y,l.A f,alpha f⟩

/-- A redundant equation can occur when sampling from the original
subgroup instead of the quotient. In that case every surviving record
multiplies the likelihood ratio by p. -/
def Lift.depth (δ y : ℝ) : ℕ :=
  if active δ (l.stage f y) then 2*(l.sectors f).card + (if y<1 then 1 else 0) + 1 else 0

theorem Lift.sectors_pure (h : f≠0) : l.sectors (pure f)=l.sectors f := by
  have k : Weyl.amplitude f ≠ 0 := by
    intro e;apply h;rw [← pure_same f,e,zero_smul]
  conv_rhs => rw [← pure_same f]
  simp [Lift.sectors,k]

namespace Draw
variable (hp : ∀ x:H,p • x=0) (iso : H ≤ perp H) {δ y : ℝ}

theorem available (hf : mass f=1) (hd : δ<1/4) (a : active δ (l.stage f y)) :
    Nonempty (Draw H) := by
  apply Fintype.card_pos_iff.mp
  by_contra! he
  have h : Fintype.card H=1 := by
    have t : Fintype.card (Draw H)+1=Fintype.card H := count_nz H;omega
  have t := l.A_positive hf
  rw [h,Nat.cast_one,one_mul] at t
  change 1/2≤y ∧ y≤3/2 ∧ y^2*l.A f<δ at a
  have q : (1:ℝ)/4 ≤ y^2 := by nlinarith [a.1]
  linarith [mul_le_mul_of_nonneg_left t (sq_nonneg y),a.2.2]

include iso in
theorem decrease (hf : mass f=1) (a : active δ (l.stage f y)) (r : SampleSpace H p) :
    l.depth (result hp l f r) δ (y*likelihood hp l f r) < l.depth f δ y := by
  unfold Lift.depth
  rw [if_pos a]
  split
  · next b =>
    change 1/2≤y*likelihood hp l f r ∧ y*likelihood hp l f r≤3/2 ∧ _ at b
    have nz : branch hp l f r.1 r.2 ≠ 0 := by
      intro e
      have k := b.1
      simp [likelihood,prob,e,mass] at k
      norm_num at k
    rw [result,l.sectors_pure _ nz]
    rcases principal hp l f iso r with e|ss
    · rw [e]
      have lk : likelihood hp l f r = p := by rw [likelihood,prob,e,hf,mul_one]
      rw [lk] at b ⊢
      have t : (2:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).two_le
      have u : (1:ℝ)/2≤y := a.1
      have z := mul_le_mul_of_nonneg_left t (by linarith : 0≤y)
      rw [if_neg (show ¬y*(p:ℝ)<1 by nlinarith),if_pos (show y<1 by linarith [b.2.1])]
      omega
    have h := card_lt_card ss
    split <;> split <;> omega
  omega

theorem next_B (r : SampleSpace H p) (y : ℝ) :
    B (l.stage (result hp l f r) (y*likelihood hp l f r)) =
      (p:ℝ)^2 * (y^2 * l.A (branch hp l f r.1 r.2)) := by
  simp only [B,Lift.stage,result,likelihood,prob,mul_pow]
  rw [← l.A_pure (branch hp l f r.1 r.2)]
  ring

include iso in
theorem drift_sum (y : ℝ) :
    (∑ r, B (l.stage (result hp l f r) (y*likelihood hp l f r))) =
      (Fintype.card (SampleSpace H p):ℝ) * (p*B (l.stage f y)) := by
  rw [Fintype.sum_prod_type]
  simp only [next_B,← mul_sum,A_sum hp l f iso,sum_const,card_univ,nsmul_eq_mul,
    SampleSpace,Fintype.card_prod,ZMod.card,Nat.cast_mul]
  rw [B,Lift.stage]
  ring
end Draw

end
end AbelPauli
#print axioms AbelPauli.Draw.decrease
#print axioms AbelPauli.Draw.drift_sum
