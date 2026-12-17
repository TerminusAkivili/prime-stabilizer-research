import FidelityBound

/- The buffer is an arbitrary joint register with room for any
number of additional cubics. Quantifying over it lets us tensor two
protocols without assuming multiplicativity of stabilizer rank. -/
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

def price (p : ℕ) [Fact p.Prime] (δ : ℝ) : ℝ :=
  mass (cubic (p:=p)) * exp (-δ)

theorem price_nn (p : ℕ) [Fact p.Prime] (δ : ℝ) : 0 ≤ price p δ :=
  mul_nonneg (mass_nonneg _) (exp_pos _).le

def Buffer (p : ℕ) [Fact p.Prime] (δ : ℝ) {X : Type} [AddCommGroup X] [Fintype X]
    (f : X → ℂ) (a : ℝ) :=
  ∀ k : ℕ, Bound p (outer f (copies k (cubic (p:=p)))) (a * price p δ ^ k)

def Good (p : ℕ) [Fact p.Prime] (δ : ℝ) {X : Type} [AddCommGroup X] [Fintype X]
    (f : X → ℂ) (a : ℝ) := 0 ≤ a ∧
  ∀ (Y : Type) [AddCommGroup Y] [Fintype Y] (g : Y → ℂ) (b : ℝ),
    0 ≤ b → Buffer p δ g b → Buffer p δ (outer f g) (a*b)

theorem Buffer.move (hf : Buffer p δ f a) (e : X ≃ Y) (ha : Gauss.Aff e)
    (he : ∀ x, g (e x) = f x) : Buffer p δ g a :=
  fun k => (hf k).move (e.prodCongr (Equiv.refl _))
    (by intro x y; ext <;> simp [ha _ _]) (by intro x; simp [outer,he])

theorem Good.mono (hf : Good p δ f a) (h : a ≤ b) : Good p δ f b :=
  ⟨hf.1.trans h,fun _ _ _ _ _ hb hg k => (hf.2 _ _ _ hb hg k).mono
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hb)
      (pow_nonneg (price_nn _ _) _))⟩

theorem Good.move (hf : Good p δ f a) (e : X ≃ Y) (ha : Gauss.Aff e)
    (he : ∀ x, g (e x) = f x) : Good p δ g a := by
  refine ⟨hf.1,?_⟩
  intro Z _ _ h b hb hh
  exact (hf.2 Z h b hb hh).move (e.prodCongr (Equiv.refl _))
    (by intro x y; ext <;> simp [ha _ _]) (by intro x; simp [outer,he])

theorem Good.scale (hf : Good p δ f a) (c : ℂ) : Good p δ (c • f) (‖c‖^2*a) := by
  refine ⟨mul_nonneg (sq_nonneg _) hf.1,?_⟩
  intro Y _ _ g b hb hg k
  have e : outer (outer (c • f) g) (copies k (cubic (p:=p))) =
      c • outer (outer f g) (copies k (cubic (p:=p))) := by
    ext; simp [outer,mul_assoc]
  rw [e,mul_assoc (‖c‖^2),mul_assoc (‖c‖^2)]
  exact (hf.2 Y g b hb hg k).scale c

theorem Good.tensor (hf : Good p δ f a) (hg : Good p δ g b) :
    Good p δ (outer f g) (a*b) := by
  refine ⟨mul_nonneg hf.1 hg.1,?_⟩
  intro Z _ _ h c hc hh
  rw [mul_assoc]
  exact (hf.2 _ _ _ (mul_nonneg hg.1 hc) (hg.2 Z h c hc hh)).move
    (Equiv.prodAssoc X Y Z).symm (by intro x y; simp)
    (by intro x; simp [outer,mul_assoc])

theorem Good.trivial (p : ℕ) [Fact p.Prime] (δ : ℝ) (f : X → ℂ) :
    Good p δ f (mass f) := by
  refine ⟨mass_nonneg _,?_⟩
  intro Y _ _ g b hb hg k
  rw [mul_assoc]
  exact ((hg k).left (mul_nonneg hb (pow_nonneg (price_nn _ _) k)) f).move
    (Equiv.prodAssoc X Y _).symm (by intro x y; simp)
    (by intro x; simp [outer,mul_assoc])

theorem Good.cubic_one (p : ℕ) [Fact p.Prime] (δ : ℝ) :
    Good p δ (cubic (p:=p)) (price p δ) := by
  refine ⟨price_nn _ _,?_⟩
  intro Y _ _ g b hb hg k
  let e : (Y × (Fin (k+1) → Triple p)) ≃ (Triple p × Y) × (Fin k → Triple p) :=
    ((Equiv.refl Y).prodCongr (Fin.consEquiv (fun _ : Fin (k+1) => Triple p)).symm).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        ((Equiv.prodComm Y _).prodCongr (Equiv.refl _)))
  have he (x : Y × (Fin (k+1) → Triple p)) :
      e x = ((x.2 0,x.1),fun i => x.2 i.succ) := rfl
  rw [show price p δ * b * price p δ ^ k = b * price p δ ^ (k+1) by rw [pow_succ]; ring]
  exact (hg (k+1)).move e (by intro x y; simp [he]; funext i; simp)
    (by intro x; simp only [he,outer,copies,Fin.prod_univ_succ]; ring)

end
end Fidelity
#print axioms Fidelity.Good.cubic_one
#print axioms Fidelity.Good.tensor
