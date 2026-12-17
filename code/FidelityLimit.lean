import FidelityRepeat

/- Remove the fixed record overhead. Rounding is handled before
taking the limit, so no uniformity in the record alphabet is needed. -/
open Finset RankTransfer RegisterPath ComplexConjugate
open scoped Classical
namespace Fidelity
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Fintype X] [Fintype Y] [Fintype Z]
    {f : X → ℂ} {g : Y → ℂ} {a b δ : ℝ}

open Postselect Real

theorem Stable.unwrap {k : ℕ} (hk : 0 < k) (hr : 0 < a)
    (hf : Stable p δ (copies k f) (a^k)) : Stable p δ f a := by
  obtain ⟨_,D,hD,h⟩ := hf
  let B := max 1 (mass f / a)
  have hb : 1 ≤ B := le_max_left _ _
  refine ⟨hr.le,D*B^k,mul_pos hD (pow_pos (zero_lt_one.trans_le hb) k),?_⟩
  intro I _
  let m := Fintype.card I / k
  let t := Fintype.card I % k
  have e : k*m+t=Fintype.card I := Nat.div_add_mod _ _
  let U := (Fin m × Fin k) ⊕ Fin t
  let w : U ≃ I := Fintype.equivOfCardEq (by
    simp only [U,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    rwa [mul_comm])
  let r : (I → X) ≃ (Fin m → Fin k → X) × (Fin t → X) :=
    (w.symm.arrowCongr (Equiv.refl X)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        ((Equiv.curry _ _ X).prodCongr (Equiv.refl _)))
  have s : Gauss.Aff r := by
    intro x y
    apply Prod.ext
    · funext i j
      change (x+y) (w (.inl (i,j))) = _ + _ - (0 : I → X) (w (.inl (i,j)))
      simp; rfl
    · funext i
      change (x+y) (w (.inr i)) = _ + _ - (0 : I → X) (w (.inr i))
      simp; rfl
  have he (x : I → X) :
      power I f x = outer (power (Fin m) (copies k f)) (copies t f) (r x) := by
    rw [power,← Equiv.prod_comp w (fun i => f (x i)),Fintype.prod_sum_type,
      Fintype.prod_prod_type]
    rfl
  have h1 : Good p δ (power (Fin m) (copies k f)) (D*(a^k)^m) := by
    simpa only [Fintype.card_fin] using power_aux _ _ _ h (Fin m)
  have h2 := Good.trivial p δ (copies t f)
  rw [mass_copies] at h2
  apply ((h1.tensor h2).pull r s he).mono
  have bound : mass f^t ≤ B^k*a^t := by
    have q : mass f ≤ B*a := (div_le_iff₀ hr).mp (le_max_right _ _)
    apply (pow_le_pow_left₀ (mass_nonneg _) q t).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (Nat.mod_lt _ hk).le) (by positivity)
  apply (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ D*(a^k)^m)).trans
  rw [← e,pow_add,pow_mul]
  exact le_of_eq (by ring)

def Anchor (p : ℕ) [Fact p.Prime] (δ : ℝ) :=
  ∀ n : ℕ, Bound p (copies n (cubic (p:=p))) (price p δ ^ n)

theorem Good.bound (hf : Good p δ f a) (ha : Anchor p δ) : Bound p f a := by
  let o := fun _ : Unit => (1:ℂ)
  have base : Buffer p δ o 1 := by
    intro k
    rw [one_mul]
    exact (ha k).move (Equiv.uniqueProd _ Unit).symm
      (by intro x y; simp) (by intro x; simp [outer,o])
  have e := hf.2 _ o 1 zero_le_one base 0
  rw [pow_zero,mul_one,mul_one] at e
  exact e.move ((Equiv.prodUnique _ _).trans (Equiv.prodUnique X Unit))
    (by intro x y; simp) (by intro x; simp [outer,o,copies])

omit [Fintype X] in
theorem ordered (p n : ℕ) [Fact p.Prime] :
    tensorClosed (dict p X) n (dict p (Fin n → X)) := by
  intro v h
  exact Gauss.Form.prod univ (f:=fun x : Fin n → X => fun i => v i (x i))
    (fun i _ => Gauss.Form.pull (h i) (a:=fun x : Fin n → X => x i) (by intro x y; simp))

theorem Stable.bound (hf : Stable p δ f a) (ha : Anchor p δ) : Bound p f a := by
  intro L _ y hy
  obtain ⟨h,D,_,hd⟩ := hf
  refine remove_constant (U:=D) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h)
    (mass_nonneg _)) (fun n _ => ?_)
  have t : Good p δ (copies n f) (D*a^n) := by
    simpa only [Fintype.card_fin] using power_aux _ _ _ hd (Fin n)
  have e := t.bound ha (Fin n → L) _ (decomposition_copies _ _ _ (ordered _ n) _ hy)
  rw [bracket_copies,norm_pow,← pow_mul,mul_comm n 2,pow_mul,mass_copies,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at e
  exact e.trans (le_of_eq (by rw [mul_pow,mul_pow]; ring))

end
end Fidelity
#print axioms Fidelity.Stable.unwrap
#print axioms Fidelity.Stable.bound
