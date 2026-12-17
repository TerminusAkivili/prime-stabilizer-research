import AbelReserve
import AbelGives
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
open Real Postselect
open Fidelity (joint power)
variable {L I : Type} [Fintype I] [Fintype L] {d n k p : ℕ} {a b γ : ℝ}

variable {J : Type} [Fintype J] {V : J → Type} [∀ j,AddCommGroup (V j)] [∀ j,Fintype (V j)]

/-- Heterogeneous instrument, no conditioning on success. In particular,
no lower bound on the probability of any record is used. -/
theorem Channel.transport (D : Channel X J V) (m : J → ℝ) (hm : ∀ j, 0≤m j)
    (h : ∀ j, Bound (D.run j f) (m j)) : Bound f (∑ j,m j) := by
  intro L _ y hy
  have t := weighted_square (fun j => bracket (D.run j f) (D.run j y))
    (fun j => (Fintype.card L:ℝ)*m j) (fun j => mass (D.run j y))
    (fun j => mul_nonneg (Nat.cast_nonneg _) (hm j)) (fun _ => mass_nonneg _)
    (fun j => h j L _ ((D.safe j).terms hy))
  rw [D.total _ _,← mul_sum,D.total.total] at t
  exact t

theorem Channel.good (D : Channel X J V) (m : J → ℝ) (hm : ∀ j, 0≤m j)
    (h : ∀ j, Good d (D.run j f) (m j)) : Good d f (∑ j,m j) := by
  intro Y _ _ u b k
  refine ⟨mul_nonneg (sum_nonneg fun j _ => hm j) k.1,fun Z _ _ n w hw => ?_⟩
  let c := exp (-discountRate d*n)
  let A := (D.withSide Y).withSide Z
  rw [sum_mul,sum_mul]
  refine A.transport (f:=pair (pair f u) w) (fun j => m j*b*c)
    (fun j => mul_nonneg (mul_nonneg (hm j) k.1) (exp_pos _).le) ?_
  intro j
  change Bound (extendOp (extendOp (D.run j)) (pair (pair f u) w)) _
  rw [side_pair,side_pair]
  exact (h j _ _ _ k).2 _ _ _ hw

theorem Can.good (hd : 2≤d) (h : Can d (discountRate d) f n a) : Good d f a := by
  induction h with
  | discard f k => exact Good.discard d f
  | unit p h =>
    exact Good.cubic (d:=d) ⟨p,Nat.mem_primeFactors.mpr ⟨Fact.out,h,by omega⟩⟩
  | raise _ _ ih => exact ih
  | scale _ c ih => exact ih.scale c
  | tensor _ _ ih ih' => exact ih.tensor ih'
  | process D m h ih =>
    refine D.good m (fun j => ?_) ih
    exact (mul_nonneg (exp_pos _).le (mass_nonneg _)).trans
      ((h j).bounds (discount_pos hd)).1

theorem Can.estimate (hd : 2≤d) (anchor : ApproxInput d)
    (h : Can d (discountRate d) f n a) : Bound f a :=
  (h.good hd).bound hd anchor

end
end AbelPauli
#print axioms AbelPauli.Channel.transport
#print axioms AbelPauli.Can.estimate
