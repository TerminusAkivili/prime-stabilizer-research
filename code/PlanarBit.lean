import PlanarCodes
open Real Finset PrimeWitness
open scoped BigOperators
namespace Planar
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {h m : ℕ}

def bit (d t : F) : Bool := decide (roots (t^2-d) = 0)
def pairs (d : F) (c : Code F h m) (x y : Controls F h) :=
  useful (fun r : Row F h => bit d (eval r x) ≠ bit d (eval r y)) c

omit [Fintype F] [DecidableEq F] in
def hyperbola (two : (2:F) ≠ 0) : (F × F) ≃ (F × F) where
  toFun t := (t.1-t.2,t.1+t.2)
  invFun u := ((u.1+u.2)/2,(u.2-u.1)/2)
  left_inv t := by apply Prod.ext <;> dsimp <;> field_simp <;> ring
  right_inv t := by apply Prod.ext <;> dsimp <;> field_simp <;> ring

theorem square_count (two : (2:F) ≠ 0) {d : F} (hd : d ≠ 0) :
    ∑ t : F, (roots (t^2-d):ℝ) = Fintype.card F - 1 := by
  let f (t : F × F) : ℝ := if t.2^2=t.1^2-d then 1 else 0
  let g (u : F × F) : ℝ := if u.1*u.2=d then 1 else 0
  have h : ∑ t, f t = ∑ u, g u := by
    refine Fintype.sum_equiv (hyperbola two) _ _ ?_
    rintro ⟨t,w⟩
    simp only [f,g,hyperbola,Equiv.coe_fn_mk]
    have eq : w^2=t^2-d ↔ (t-w)*(t+w)=d := by
      constructor <;> intro hw <;> linear_combination -hw
    simp only [eq]
  have inner (a : F) : (∑ b, g (a,b)) = if a=0 then (0:ℝ) else 1 := by
    by_cases z : a=0
    · simp [g,z,hd.symm]
    rw [if_neg z,sum_eq_single (d/a)]
    · simp [g,mul_div_cancel₀ _ z]
    · intro b _ hb
      exact if_neg (fun e => hb ((eq_div_iff z).mpr ((mul_comm b a).trans e)))
    · simp
  have left (t : F) : (roots (t^2-d):ℝ) = ∑ w, f (t,w) := by
    simp [roots,f]
  simp only [left]
  rw [← Fintype.sum_prod_type f,h,Fintype.sum_prod_type]
  have val (a : F) : (if a=0 then 0 else 1:ℝ) = 1 - (if a=0 then 1 else 0) := by
    split <;> simp
  simp [inner,val,sum_sub_distrib]

def fraction (d t : F) : ℝ := if bit d t then 0 else 1

theorem zero_avg (two : (2:F) ≠ 0) (odd : ringChar F ≠ 2) {d : F} (hd : ¬IsSquare d) :
    (𝔼 t, fraction d t) = ((Fintype.card F:ℝ)-1)/(2*Fintype.card F) := by
  have h (t : F) : fraction d t = (roots (t^2-d):ℝ)*2⁻¹ := by
    rcases two_or_zero odd d t hd with ⟨e,_⟩|⟨e,_⟩ <;> norm_num [fraction,bit,e]
  have nd : d ≠ 0 := fun h => hd (h.symm ▸ IsSquare.zero)
  simp only [Fintype.expect_eq_sum_div_card,h,← sum_mul,square_count two nd]
  ring

def coin (n : ℝ) := (n^2-1)/(2*n^2)

theorem different (two : (2:F) ≠ 0) (odd : ringChar F ≠ 2) {d : F} (hd : ¬IsSquare d) :
    (𝔼 x, 𝔼 y, if bit d x ≠ bit d y then (1:ℝ) else 0) = coin (Fintype.card F) := by
  have e (x y : F) : (if bit d x ≠ bit d y then (1:ℝ) else 0) =
      fraction d x+fraction d y-2*(fraction d x*fraction d y) := by
    unfold fraction
    cases bit d x <;> cases bit d y <;> norm_num
  simp only [e,expect_sub_distrib,expect_add_distrib,← mul_expect,
    ← expect_mul,Fintype.expect_const,zero_avg two odd hd,coin]
  have pn : (0:ℝ) < Fintype.card F := by positivity
  field_simp
  ring

theorem bits_law (two : (2:F) ≠ 0) (odd : ringChar F ≠ 2)
    {d : F} (hd : ¬IsSquare d) (x y : Controls F h) (hx : x ≠ y) :
    BinLaw m (coin (Fintype.card F)) (fun c : Code F h m => (pairs d c x y).card) := by
  apply independent
  exact (uniform_row hx (fun a b => if bit d a ≠ bit d b then (1:ℝ) else 0)).trans
    (different two odd hd)
end
end Planar
#print axioms Planar.bits_law

