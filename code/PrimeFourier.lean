/- Spectral support of the one-qudit filter. The field is prime
   throughout. NonPauli excludes an eigenvector with nonzero shift,
   precisely the relevant condition when the support is full. -/
import Coherent
import Mathlib.Tactic.FinCases
open Finset ComplexConjugate PrimeWitness
namespace PrimeFourier
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (χ : AddChar (ZMod p) ℂ) (prim : χ.IsPrimitive)

def four (g : (ZMod p) → ℂ) (k : (ZMod p)) := ∑ y, χ (y*k)*g y

def NonPauli (f : (ZMod p) → ℂ) : Prop :=
  ∀ d : (ZMod p), d ≠ 0 → ∀ (k : (ZMod p)) (c : ℂ), ¬ ∀ y, f (y+d) = c * χ (y*k) * f y

theorem char_ne (u : (ZMod p)) : χ u ≠ 0 := by
  intro h
  have e := χ.norm_apply u
  rw [h,norm_zero] at e
  exact zero_ne_one e

theorem iterate (c : (ZMod p)) (hc : c ≠ 0) (P : (ZMod p) → Prop) (h0 : P 0)
    (step : ∀ y, P y → P (y+c)) (y : (ZMod p)) : P y := by
  have h (n : ℕ) : P ((n : (ZMod p))*c) := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact step _ ih
  simpa [ZMod.natCast_zmod_val,div_mul_cancel₀ _ hc] using h (y/c).val

theorem translate (g : (ZMod p) → ℂ) (c k : (ZMod p)) :
    four χ (fun y => g (y+c)) k = χ (-(c*k))*four χ g k := by
  rw [four,four,Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight c)
  intro x
  simp only [Equiv.coe_addRight]
  rw [← mul_assoc,← AddChar.map_add_eq_mul]
  congr 2
  ring

include prim
theorem cancel (k : (ZMod p)) (hk : k ≠ 0) : ∑ y, χ (y*k) = 0 := by
  simp_rw [mul_comm _ k]
  exact AddChar.sum_eq_zero_of_ne_one (prim hk)

theorem inversion (g : (ZMod p) → ℂ) (t : (ZMod p)) :
    ∑ k, conj (χ (t*k)) * four χ g k = (p:ℂ) * g t := by
  simp only [four,mul_sum]
  rw [sum_comm]
  have e (y : (ZMod p)) : ∑ k, conj (χ (t*k)) * (χ (y*k) * g y) =
       (if t=y then (p:ℂ) else 0) * g y := by
    simp only [← mul_assoc, ← sum_mul,Coherent.orthogonal χ prim,ZMod.card]
  simp only [e,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

theorem nonconstant_mode (g : (ZMod p) → ℂ) (hn : ¬ ∀ y, g y = g 0) :
    ∃ k, k ≠ 0 ∧ four χ g k ≠ 0 := by
  by_contra! h
  apply hn
  have f (t : (ZMod p)) : (p:ℂ)*g t = four χ g 0 := by
    rw [← inversion χ prim]
    rw [sum_eq_single 0]
    · simp
    · intro k _ hk; simp [h k hk]
    · simp
  intro y
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  exact mul_left_cancel₀ hp ((f y).trans (f 0).symm)

theorem not_eigen (f : (ZMod p) → ℂ) (hf : ∀ x, f x ≠ 0) (hn : NonPauli χ f)
    {c d : (ZMod p)} (hc : c ≠ 0) (hd : d ≠ 0) (w : ℂ)
    (eig : ∀ y, f (y+c+d)/f (y+c) = w * (f (y+d)/f y)) : False := by
  let g (y : (ZMod p)) := f (y+d)/f y
  have hnc : ¬ ∀ y, g y = g 0 := by
    intro h
    apply hn d hd 0 (g 0)
    intro y
    simpa using (div_eq_iff (hf y)).mp (h y)
  obtain ⟨k,_,hk⟩ := nonconstant_mode χ prim g hnc
  have shift : ∀ y, g (y+c) = w * g y := eig
  have e := translate χ g c k
  have hw : w = χ (-(c*k)) := by
    rw [show (fun y => g (y+c)) = fun y => w*g y from funext shift] at e
    unfold four at e
    simp_rw [mul_left_comm _ w] at e
    rw [← Finset.mul_sum] at e
    exact mul_right_cancel₀ hk e
  have hg (y : (ZMod p)) : g y = g 0 * χ (y*(-k)) := by
    refine iterate c hc (fun x => g x = g 0*χ (x*(-k))) (by simp) ?_ y
    intro x h
    rw [shift,h,hw,add_mul,AddChar.map_add_eq_mul,mul_neg c]
    ring
  exact hn d hd (-k) (g 0) (fun y => (div_eq_iff (hf y)).mp (hg y))

def ratio (f : (ZMod p) → ℂ) (c d y : (ZMod p)) := f (y+c)*f (y+d)/(f y * f (y+c+d))

theorem nonconstant_ratio (f : (ZMod p) → ℂ) (hf : ∀ x, f x ≠ 0) (hn : NonPauli χ f)
    {c d : (ZMod p)} (hc : c ≠ 0) (hd : d ≠ 0) :
    ¬ ∀ y, ratio f c d y = ratio f c d 0 := by
  intro h
  have nz : ratio f c d 0 ≠ 0 :=
    div_ne_zero (mul_ne_zero (hf _) (hf _)) (mul_ne_zero (hf _) (hf _))
  exact not_eigen χ prim f hf hn hc hd (ratio f c d 0)⁻¹
    (PrimeWitness.mixed_ratio f hf c d _ nz h)


omit prim in
theorem scaled (g : ZMod p → ℂ) (k : ZMod p) (c : ℂ) :
    four χ (fun y => c*g y) k = c * four χ g k := by
  unfold four
  rw [Finset.mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

omit prim in
theorem variation (f : ZMod p → ℂ) (hf : ∀ x, f x ≠ 0)
    (hn : NonPauli χ f) (d : ZMod p) (hd : d ≠ 0) :
    ¬ ∀ y, f (y+d)/f y = f (0+d)/f 0 := by
  intro h
  apply hn d hd 0 (f (0+d)/f 0)
  intro y
  simpa using (div_eq_iff (hf y)).mp (h y)

omit prim
end

noncomputable section Ternary
local notation "Q₃" => ZMod 3

theorem ternary_modes (χ : AddChar Q₃ ℂ) (prim : χ.IsPrimitive)
    (g h : Q₃ → ℂ)
    (recip : ∀ y, g y * h (y+1) = 1)
    (hn : ∀ (k : Q₃) (c : ℂ), ¬ ∀ y, g y = c * χ (y*k)) :
    ∃ k, k ≠ 0 ∧ four χ g k ≠ 0 ∧ four χ h k ≠ 0 := by
  have gnc : ¬ ∀ y, g y = g 0 := by
    intro he
    exact hn 0 (g 0) (fun y => by simpa using he y)
  have hnc : ¬ ∀ y, h y = h 0 := by
    intro he
    apply gnc
    have eq y : g y * h 0 = 1 := by rw [← he (y+1),recip]
    have nz : h 0 ≠ 0 := by
      have e := eq 0
      intro h0
      simp [h0] at e
    exact fun y => mul_right_cancel₀ nz ((eq y).trans (eq 0).symm)
  obtain ⟨k,hk,G⟩ := nonconstant_mode χ prim g gnc
  obtain ⟨l,hl,H⟩ := nonconstant_mode χ prim h hnc
  by_contra! disjoint
  have H0 := disjoint k hk G
  have hnk : l ≠ k := by rintro rfl; exact H H0
  have eq : l = -k := by
    have e : ∀ i j : Q₃, i ≠ 0 → j ≠ 0 → j ≠ i → j = -i := by decide
    exact e k l hk hl hnk
  subst l
  have G0 : four χ g (-k) = 0 := by
    by_contra h
    exact H (disjoint _ hl h)
  have ne : k ≠ -k := Ne.symm hnk
  have enum : (univ : Finset Q₃) = {0,k,-k} := by
    have e : ∀ t : Q₃, t ≠ 0 → (univ : Finset Q₃) = {0,t,-t} := by decide
    exact e k hk
  let A := four χ g 0
  let B := four χ g k
  have expand (y : Q₃) : (3:ℂ) * g y = A + B * χ (y*(-k)) := by
    have e := inversion χ prim g y
    rw [enum,sum_insert (by simp [hk.symm,hl.symm]),
        sum_insert (by simp [ne]),sum_singleton] at e
    simp [G0,← AddChar.map_neg_eq_conj] at e
    dsimp [A,B]
    rw [mul_neg]
    simpa [mul_comm] using e.symm
  have An : A ≠ 0 := by
    intro hz
    apply hn (-k) (B/3)
    intro y
    have h := expand y
    rw [hz] at h
    linear_combination h / 3
  have rel : (-k)+(-k) = k := by
    have e : ∀ t : Q₃, -t + -t = t := by decide
    exact e k
  let h' (y : Q₃) := h (y+1)
  have term (y : Q₃) : 3*χ (y*(-k)) =
      A*(χ (y*(-k))*h' y) + B*(χ (y*k)*h' y) := by
    have chi : χ (y*(-k))*χ (y*(-k)) = χ (y*k) := by
      rw [← AddChar.map_add_eq_mul,← mul_add,rel]
    dsimp [h']
    calc
      _ = (3*g y)*χ (y*(-k))*h (y+1) := by
        linear_combination -3*χ (y*(-k))*recip y
      _ = _ := by rw [expand,← chi]; ring
  have e := Finset.sum_congr (s₁ := univ) rfl (fun y _ => term y)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, cancel χ prim _ hl] at e
  change 3*0 = A * four χ (fun y => h (y+1)) (-k) +
    B * four χ (fun y => h (y+1)) k at e
  rw [translate,translate,H0,mul_zero,mul_zero,mul_zero,add_zero] at e
  exact (mul_ne_zero An (mul_ne_zero (char_ne _ _) H)) e.symm

end Ternary
end PrimeFourier
