import FidelityGood

/- A single condition on columns certifies arbitrary entangled inputs
and arbitrary ancillary registers. Each coefficient array is itself a
Gaussian path sum. -/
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

variable {J : Type} [Fintype J]
abbrev Kernel (X Y : Type) := X × Y → ℂ

def act (K : Kernel X Y) (f : X → ℂ) (y : Y) := ∑ x, K (x,y) * f x

def lift (K : Kernel X Y) (v : X × Z → ℂ) (yz : Y × Z) :=
  act K (fun x => v (x,yz.2)) yz.1

structure Gate (p : ℕ) [Fact p.Prime] {J X Y : Type} [Fintype J]
    [AddCommGroup X] [AddCommGroup Y] [Fintype Y] (K : J → Kernel X Y) : Prop where
  gauss : ∀ j, Gauss.Form p (K j)
  gram : ∀ x x', (∑ j, ∑ y, conj (K j (x,y)) * K j (x',y)) = if x=x' then 1 else 0

variable {K : J → Kernel X Y}

omit [AddCommGroup X] [AddCommGroup Y] [Fintype Y] in
theorem act_scale (M : Kernel X Y) (c : ℂ) (f : X → ℂ) :
    act M (c • f) = c • act M f := by
  funext y
  simp only [act,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

omit [AddCommGroup X] [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z] in
theorem lift_outer (M : Kernel X Y) (f : X → ℂ) (g : Z → ℂ) :
    lift M (outer f g) = outer (act M f) g := by
  funext y
  simp [act,lift,outer,Finset.sum_mul,mul_assoc]

theorem Gate.complete (h : Gate p K) (f g : X → ℂ) :
    ∑ j, bracket (act (K j) f) (act (K j) g) = bracket f g := by
  let t (u : J × Y) (v : X × X) :=
    (conj (K u.1 (v.1,u.2))*K u.1 (v.2,u.2))*(conj (f v.1)*g v.2)
  calc
    _ = ∑ u : J × Y, ∑ v : X × X, t u v := by
      simp only [bracket,act,map_sum,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,t]
      refine sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => ?_))
      rw [sum_comm]
      refine sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => ?_))
      rw [map_mul]; ring
    _ = _ := by
      rw [sum_comm]
      simp only [t,Fintype.sum_prod_type,← Finset.sum_mul,h.gram]
      simp [bracket]

theorem Gate.conserves (h : Gate p K) (f : X → ℂ) :
    ∑ j, mass (act (K j) f) = mass f := by
  simp only [mass_re,← Complex.re_sum,h.complete]

omit [AddCommGroup Z] in
theorem Gate.spectator (h : Gate p K) (u v : X × Z → ℂ) :
    ∑ j, bracket (lift (K j) u) (lift (K j) v) = bracket u v := by
  simp only [bracket,Fintype.sum_prod_type_right]
  rw [sum_comm]
  exact sum_congr rfl (fun z _ => h.complete (fun x => u (x,z)) (fun x => v (x,z)))

omit [AddCommGroup Z] in
theorem Gate.balance (h : Gate p K) (u : X × Z → ℂ) :
    ∑ j, mass (lift (K j) u) = mass u := by
  simp only [mass_re,← Complex.re_sum,h.spectator]

variable [Module (ZMod p) X]

omit [Fintype Y] in
theorem act_gauss {M : Kernel X Y} (hm : Gauss.Form p M) (hf : Gauss.Form p f) :
    Gauss.Form p (act M f) :=
  Gauss.Form.marginal (((hm.pull (a:=fun z : Y × X => (z.2,z.1))
    (by intro x y; simp))).mul (hf.pull (a:=Prod.snd) (by intro x y; simp)))

omit [Fintype Y] [Fintype Z] in
theorem lift_gauss {M : Kernel X Y} (hm : Gauss.Form p M)
    {v : X × Z → ℂ} (hv : Gauss.Form p v) : Gauss.Form p (lift M v) :=
  Gauss.Form.marginal ((hm.pull (a:=fun z : (Y × Z) × X => (z.2,z.1.1))
    (by intro x y; simp)).mul (hv.pull (a:=fun z : (Y × Z) × X => (z.2,z.1.2)) (by intro x y; simp)))

omit [Fintype Y] [Fintype Z] in
theorem lift_decomp {M : Kernel X Y} (hm : Gauss.Form p M)
    {L : Type} [Fintype L] {v : X × Z → ℂ} (hv : Decomposes (dict p _) L v) :
    Decomposes (dict p _) L (lift M v) := by
  obtain ⟨s,h,rfl⟩ := hv
  refine ⟨fun i => lift M (s i),fun i => lift_gauss hm (h i),?_⟩
  funext y
  simp only [lift,act,sum_apply,Finset.mul_sum]
  exact sum_comm

theorem Gate.transfer (h : Gate p K) (f : X → ℂ) (g : Z → ℂ) (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j)
    (hu : ∀ j, Bound p (outer (act (K j) f) g) (w j)) :
    Bound p (outer f g) (∑ j, w j) := by
  intro L _ y hy
  have e := weighted_square
    (fun j => bracket (lift (K j) (outer f g)) (lift (K j) y))
    (fun j => (Fintype.card L : ℝ)*w j) (fun j => mass (lift (K j) y))
    (fun j => mul_nonneg (Nat.cast_nonneg _) (hw j)) (fun _ => mass_nonneg _)
    (fun j => by dsimp only; rw [lift_outer]; exact hu j L _ (lift_decomp (h.gauss j) hy))
  rwa [h.spectator,h.balance,← Finset.mul_sum] at e

theorem Gate.good (h : Gate p K) {w : J → ℝ}
    (hu : ∀ j, Good p δ (act (K j) f) (w j)) :
    Good p δ f (∑ j, w j) := by
  refine ⟨sum_nonneg (fun j _ => (hu j).1),?_⟩
  intro Z _ _ g b hb hg k
  rw [Finset.sum_mul,Finset.sum_mul]
  have e := h.transfer f (outer g (copies k (Postselect.cubic (p:=p))))
    (fun j => w j*b*price p δ^k) (fun j => mul_nonneg (mul_nonneg (hu j).1 hb)
      (pow_nonneg (price_nn _ _) _)) (fun j =>
      ((hu j).2 Z g b hb hg k).move (Equiv.prodAssoc _ _ _) (by intro x y; simp)
        (by intro x; simp [outer,mul_assoc]))
  exact e.move (Equiv.prodAssoc _ _ _).symm (by intro x y; simp)
    (by intro x; simp [outer,mul_assoc])

end
end Fidelity
#print axioms Fidelity.Gate.good
