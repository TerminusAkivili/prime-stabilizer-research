import FidelityBranch

/- Complete a selected nonzero Gaussian map by taking its full
orbit under input translations and modulations. The zero label
has the original action up to a fixed nonzero scalar. -/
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

open Real Postselect
variable [Module (ZMod p) X]
abbrev Dual (p : ℕ) [Fact p.Prime] (X : Type) [AddCommGroup X] [Module (ZMod p) X] :=
  X →ₗ[ZMod p] ZMod p

def twirl (p : ℕ) [Fact p.Prime] {X Y : Type} [AddCommGroup X] [Module (ZMod p) X]
    (K : Kernel X Y) (c : ℂ) (j : Dual p X × X) (z : X × Y) :=
  c * ZMod.stdAddChar (j.1 z.1) * K (z.1+j.2,z.2)

variable {K : Kernel X Y}

omit [Fintype X] [Fintype Y] in
theorem twirl_form (h : Gauss.Form p K) (c : ℂ) (j : Dual p X × X) :
    Gauss.Form p (twirl p K c j) := by
  have t : Gauss.Aff (fun z : X × Y => j.1 z.1) := by intro x y; simp
  exact ((Gauss.Form.const p c).mul (Gauss.Form.phase t.quadratic)).mul
    (h.pull (a:=fun z : X × Y => (z.1+j.2,z.2)) (by intro x y; simp; abel))

omit [Fintype X] in
theorem phase_diff (l : Dual p X) (x t : X) : conj (χ (l x)) * χ (l t) = χ (l (t-x)) := by
  rw [map_sub,sub_eq_neg_add,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]

variable [Fintype (Dual p X)]

omit [AddCommGroup Y] in
theorem twirl_gram (K : Kernel X Y) (c : ℂ) (x x' : X) :
    (∑ j, ∑ y, conj (twirl p K c j (x,y))*twirl p K c j (x',y)) =
      if x=x' then ((‖c‖^2 * Fintype.card (Dual p X) * mass K : ℝ) : ℂ) else 0 := by
  let t (u : X × Y) := conj (K (x+u.1,u.2))*K (x'+u.1,u.2)
  have e : (∑ j, ∑ y, conj (twirl p K c j (x,y))*twirl p K c j (x',y)) =
      conj c*c*(∑ l : Dual p X, χ (l (x'-x))) * ∑ u, t u := by
    rw [Fintype.sum_prod_type,Finset.mul_sum (f:=fun l : Dual p X => χ (l (x'-x))),Finset.sum_mul]
    refine sum_congr rfl (fun l _ => ?_)
    rw [← phase_diff,Fintype.sum_prod_type,Finset.mul_sum]
    refine sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine sum_congr rfl (fun y _ => ?_)
    simp only [twirl,t,map_mul]
    ring
  rw [e,Gauss.dualDelta,sub_eq_zero,eq_comm (a:=x')]
  split
  · next h =>
      subst x'
      have hx : (∑ u, t u) = (mass K:ℂ) := by
        simp only [t,mass,Complex.ofReal_sum]
        exact Fintype.sum_equiv ((Equiv.addLeft x).prodCongr (Equiv.refl Y)) _ _
          (by rintro ⟨i,y⟩; simp [Complex.conj_mul'])
      rw [hx,Complex.conj_mul']
      push_cast; rfl
  · simp

theorem twirl_gate (h : Gauss.Form p K) (hn : K ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ Gate p (twirl p K c) := by
  have hp : 0 < mass K := (mass_nonneg _).lt_of_ne (Ne.symm (mt (mass_zero _).mp hn))
  let r := (Fintype.card (Dual p X):ℝ) * mass K
  have hr : 0 < r := by unfold r; positivity
  let c : ℂ := ((√r)⁻¹ : ℝ)
  have he : ‖c‖^2 * Fintype.card (Dual p X) * mass K = 1 := by
    rw [mul_assoc,show (Fintype.card (Dual p X):ℝ)*mass K = r from rfl]
    unfold c
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,sq_sqrt hr.le,inv_mul_cancel₀ hr.ne']
  refine ⟨c,by intro h; simp [h] at he,twirl_form h c,?_⟩
  intro x x'
  rw [twirl_gram,he,Complex.ofReal_one]

omit [AddCommGroup Y] [Fintype Y] [Fintype (Dual p X)] in
theorem twirl_zero (K : Kernel X Y) (c : ℂ) (f : X → ℂ) :
    act (twirl p K c 0) f = c • act K f := by
  funext y
  simp [act,twirl,Finset.mul_sum,mul_assoc]

end
end Fidelity
#print axioms Fidelity.twirl_gate
