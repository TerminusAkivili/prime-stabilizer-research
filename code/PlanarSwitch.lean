import PlanarLift
open Finset Coherent PrimeWitness RootMoments
open scoped BigOperators
namespace Planar
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def digit (d t : F) : F := if bit d t then 1 else 0
def change (d t : F) : Equiv.Perm (Pair F) :=
  if bit d t then Equiv.prodComm _ _ else Equiv.refl _

theorem changes {d t t' : F} (h : bit d t ≠ bit d t') :
    (change d t').symm.trans (change d t) = Equiv.prodComm _ _ := by
  unfold change
  cases h1 : bit d t <;> cases h2 : bit d t' <;> simp_all

theorem digit_roots (odd : ringChar F ≠ 2) {d : F} (hd : ¬IsSquare d) (t b : F)
    (hb : b^2-b=0) :
    roots (arg d (t^2-d) 0 b) = if b=digit d t then 2 else 0 := by
  have eq : b=0 ∨ b=1 := by
    rw [show b^2-b=b*(b-1) by ring,mul_eq_zero,sub_eq_zero] at hb
    exact hb
  rcases two_or_zero odd d t hd with ⟨h,g⟩|⟨h,g⟩ <;>
    rcases eq with rfl|rfl <;> norm_num [digit,bit,arg,h,g]

theorem digit_ok (d t : F) : digit d t ^ 2 - digit d t = 0 := by
  unfold digit
  split <;> ring

theorem coeff_clean (odd : ringChar F ≠ 2) {d : F} (hd : ¬IsSquare d) (t : F)
    (θ : F → F → F → ℂ) (same : ∀ b D w, θ b D w = θ b 0 w) (b D : F) :
    coeff d (t^2-d) 0 0 θ b D =
    if b=digit d t then coeff d (t^2-d) 0 0 θ (digit d t) 0 else 0 := by
  by_cases he : b=digit d t
  · rw [if_pos he,he]
    simp only [coeff,same _ D]
  rw [if_neg he,coeff]
  split
  · rename_i hb
    have hr := digit_roots odd hd t b hb
    rw [if_neg he,roots,Int.natCast_eq_zero,card_eq_zero] at hr
    rw [hr,sum_empty]
  · rfl

theorem coeff_fixed (odd : ringChar F ≠ 2) {d : F} (hd : ¬IsSquare d) (t : F) :
    coeff d (t^2-d) 0 0 (fun _ _ _ => 1) (digit d t) 0 = 1 := by
  have hr := digit_roots odd hd t _ (digit_ok d t)
  rw [if_pos rfl,roots] at hr
  have card : (univ.filter fun w : F => w^2=arg d (t^2-d) 0 (digit d t)).card = 2 :=
    by exact_mod_cast hr
  rw [coeff,if_pos (digit_ok d t),sum_const,card]
  norm_num

theorem clean_witness (χ : AddChar F ℂ) (odd : ringChar F ≠ 2) {d : F} (hd : ¬IsSquare d)
    (t : F) (θ : F → F → F → ℂ) (same : ∀ b D w, θ b D w = θ b 0 w)
    (ν μ E D : F) :
    χ (-(digit d t * μ)) *
      witnessK χ 0 (coeff d (t^2-d) 0 0 θ) ν μ E D =
    if E=(1-2*digit d t)*D then coeff d (t^2-d) 0 0 θ (digit d t) 0 else 0 := by
  rw [witnessK,sum_eq_single (digit d t)]
  · rw [add_zero,coeff_clean odd hd t θ same,if_pos rfl]
    by_cases h : E=(1-2*digit d t)*D
    · have eq : D-(1-2*digit d t)*E = 0 := by
        rw [h]
        linear_combination (-4*D)*(digit_ok d t)
      rw [if_pos h,eq,zero_mul,AddChar.map_zero_eq_one,one_mul,← mul_assoc,
        ← AddChar.map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one,one_mul]
    · simp [h]
  · intro b _ hb
    rw [coeff_clean odd hd t θ same,if_neg hb]
    simp
  · simp

theorem sound_switch (two : (2:F) ≠ 0) (d t : F) (x y : Pair F) :
    x=change d t y ↔
    sumD x=sumD y ∧ difD x=(1-2*digit d t)*difD y := by
  have inj := (coords two).injective
  have eq (a b : Pair F) : a=b ↔ sumD a=sumD b ∧ difD a=difD b :=
    inj.eq_iff.symm.trans Prod.ext_iff
  rw [eq]
  by_cases h : bit d t = true
  · simp [change,digit,h,sumD,difD,add_comm]
    ring_nf
    simp
  · simp [change,digit,h]

theorem clean_lift (χ : AddChar F ℂ) (two : (2:F) ≠ 0) (odd : ringChar F ≠ 2)
    {d : F} (hd : ¬IsSquare d) (t : F)
    (θ : F → F → F → ℂ) (same : ∀ b D w, θ b D w = θ b 0 w) (ν μ : F) (x y : Pair F) :
    χ (-(digit d t * μ)) * liftK
      (witnessK χ 0 (coeff d (t^2-d) 0 0 θ) ν μ) x y =
    coeff d (t^2-d) 0 0 θ (digit d t) 0 * permK (change d t) x y := by
  simp only [liftK,permK,mul_ite,clean_witness χ odd hd t θ same,sound_switch two,
    ite_and,mul_one,mul_zero]

end
end Planar
#print axioms Planar.clean_lift

