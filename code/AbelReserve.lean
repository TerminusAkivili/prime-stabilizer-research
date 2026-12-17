import AbelBundle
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

theorem Bundle.estimate (hd : 2≤d) (anchor : ApproxInput d) (h : Bundle d n f) :
    Bound f (exp (-discountRate d*n)) := by
  obtain ⟨m,rfl,e⟩ := h
  obtain ⟨q,k⟩ := common_prime hd m
  obtain ⟨Y,_,_,g,w,hg,co,t⟩ := e q
  have c : (Fintype.card Y).Coprime (Fintype.card (Fin (m q) → Triple q.val)) := by
    rw [Fintype.card_fun]
    apply Nat.Coprime.pow_right
    simp only [Triple,Fintype.card_prod,ZMod.card]
    exact co.mul_right (co.mul_right co)
  have b := (anchor.base q (m q)).contract (by positivity) c hg
  exact (b.move w t).mono (discount_le hd k)

/-- Bound remains usable after adding any mixed product of normalized
cubic outputs. A protocol with cost a acts on every such bound. -/
def Reserve (d : ℕ) (f : X → ℂ) (a : ℝ) :=
  0≤a ∧ ∀ (Y : Type) [AddCommGroup Y] [Fintype Y] (n : ℕ) (w : Y → ℂ),
    Bundle d n w → Bound (pair f w) (a * exp (-discountRate d*n))

def Good (d : ℕ) (f : X → ℂ) (a : ℝ) :=
  ∀ (Y : Type) [AddCommGroup Y] [Fintype Y] (u : Y → ℂ) (b : ℝ),
    Reserve d u b → Reserve d (pair f u) (a*b)

variable {u : Y → ℂ}

theorem Reserve.pull (h : Reserve d f a) (e : Y ≃+ X) (t : ∀ y,u y=f (e y)) :
    Reserve d u a := by
  refine ⟨h.1,fun Z _ _ n w hw => ?_⟩
  exact (h.2 _ _ _ hw).pull (e.prodCongr (AddEquiv.refl Z))
    (fun y => congrArg (· * w y.2) (t y.1))

theorem Good.tensor (h : Good d f a) (k : Good d u b) : Good d (pair f u) (a*b) := by
  intro Z _ _ v c hv
  rw [mul_assoc]
  exact (h _ _ _ (k _ _ _ hv)).pull AddEquiv.prodAssoc
    (fun y => mul_assoc (f y.1.1) (u y.1.2) (v y.2))

theorem Good.discard (d : ℕ) (f : X → ℂ) : Good d f (mass f) := by
  intro Y _ _ u b h
  refine ⟨mul_nonneg (mass_nonneg _) h.1,fun Z _ _ n w hw => ?_⟩
  rw [mul_assoc]
  exact ((h.2 _ n w hw).left (mul_nonneg h.1 (exp_pos _).le) f).pull
    AddEquiv.prodAssoc (fun y => mul_assoc (f y.1.1) (u y.1.2) (w y.2))

theorem Good.cubic (q : Divisor d) : Good d (Planar.cubicUnit q.val) (exp (-discountRate d)) := by
  intro Y _ _ u b h
  refine ⟨mul_nonneg (exp_pos _).le h.1,fun Z _ _ n w hw => ?_⟩
  let v := Planar.cubicUnit q.val
  have k := h.2 _ _ _ (hw.more q)
  have e : exp (-discountRate d)*b * exp (-discountRate d*n) =
      b * exp (-discountRate d*↑(n+1)) := by
    rw [Nat.cast_succ,mul_add,mul_one,exp_add];ring
  rw [e]
  refine k.pull (AddEquiv.prodAssoc.trans (swapHead (Triple q.val) Y Z)) ?_
  intro y
  change v y.1.1*u y.1.2*w y.2=u y.1.2*(v y.1.1*w y.2)
  ring

theorem Good.scale (h : Good d f a) (c : ℂ) : Good d (c • f) (‖c‖^2*a) := by
  intro Y _ _ u b k
  have l := h Y u b k
  rw [mul_assoc]
  refine ⟨mul_nonneg (sq_nonneg _) l.1,fun Z _ _ n w hw => ?_⟩
  have e : pair (pair (c • f) u) w=c • pair (pair f u) w :=
    funext fun _ => by simp [pair,mul_assoc]
  rw [e,mul_assoc]
  exact (l.2 Z n w hw).scale c

theorem Reserve.bound (h : Reserve d f a) : Bound f a := by
  have t := h.2 _ _ _ (Bundle.empty d)
  rw [Nat.cast_zero,mul_zero,exp_zero,mul_one] at t
  exact t.pull AddEquiv.prodUnique.symm (fun x => (mul_one (f x)).symm)

theorem Good.bound (hd : 2≤d) (anchor : ApproxInput d) (h : Good d f a) : Bound f a := by
  have r : Reserve d (1 : Unit → ℂ) 1 := by
    refine ⟨zero_le_one,fun Y _ _ n w hw => ?_⟩
    rw [one_mul]
    exact (hw.estimate hd anchor).pull AddEquiv.uniqueProd (fun x => one_mul (w x.2))
  have t := (h _ _ _ r).bound
  rw [mul_one] at t
  exact t.pull AddEquiv.prodUnique.symm (fun x => (mul_one (f x)).symm)

end
end AbelPauli
#print axioms AbelPauli.Bundle.estimate
#print axioms AbelPauli.Good.cubic
#print axioms AbelPauli.Good.bound
