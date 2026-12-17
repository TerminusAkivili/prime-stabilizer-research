import GaussBasis
open Finset Gauss CubicBound
namespace Planar
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m b h k n : ℕ}
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {K Z H : Type} [Fintype K] [DecidableEq K]
  [AddCommGroup H] [Module (ZMod p) H] [Fintype H]

abbrev Site (R : Type) := R × Pair R × Pair R
abbrev Screen (R : Type) (h m : ℕ) := Controls R h × Data R m × Data R m

/-- One actual path sum per site. The arbitrary correction may depend
on the control register and the classical choice, but not on data or on
the hidden register. -/
structure Paths (p : ℕ) [Fact p.Prime] (K Z H : Type) [Fintype K] [DecidableEq K]
    [AddCommGroup H] [Fintype H] (s : Schedule K (Label p))
    (U : Gate K (Label p) (ZMod p) Z) where
  tests : ∀ e, s.keep e = !(wide e)
  correction : Z → ZMod p → ℂ
  args : Z → Site (ZMod p) × H → K → Label p
  affine : ∀ a, Aff (args a)
  weight : Z → Site (ZMod p) × H → ℂ
  quadratic : ∀ a, Form p (weight a)
  equation : ∀ (a : Z) t e x z, U t e a x z = correction a t *
    ∑ y, weight a ((t,x,z),y)*basis e (args a ((t,x,z),y))

def testArgs (z : Pair F) : Label p := ![0,z.1,z.2]

theorem test_sum (e : Label p) :
    (∑ z : Pair F, leaf e (testArgs z)) =
      (if !(wide e) then (p:ℂ)*(p:ℂ) else 0) := by
  have a (k : F) : (∑ y, χ (k*y)) = if k=0 then (p:ℂ) else 0 := by
    by_cases hk : k=0
    · simp [hk,ZMod.card]
    rw [if_neg hk]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hk)
  rw [Fintype.sum_prod_type]
  simp only [leaf,component,testArgs,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,zero_mul,mul_zero,add_zero,zero_add,
    AddChar.map_add_eq_mul]
  change (∑ x : F, ∑ y : F, χ (e 1*x)*χ (e 2*y)) = _
  rw [← sum_mul_sum,a,a]
  by_cases h : e 1=0 <;> by_cases k : e 2=0 <;> simp [h,k,wide]

variable {s : Schedule K (Label p)} {U : Gate K (Label p) (ZMod p) Z}
namespace Paths
variable (P : Paths p K Z H s U) (c : Code (ZMod p) h m) (a : Fin m → Z)

abbrev Aux (H R : Type) (m b : ℕ) := (Fin m → H) × (Fin b → Pair R)
abbrev Total (H R : Type) (h m b : ℕ) := Screen R h m × Aux H R m b

def point (c : Code F h m) (i : Fin m) (z : Total H F h m b) : Site F × H :=
  ((eval (c i) z.1.1,z.1.2.1 i,z.1.2.2 i),z.2.1 i)

omit [Module (ZMod p) H] [Fintype H] in
theorem affine_point (i : Fin m) : Aff (point (b:=b) (H:=H) c i) := by
  intro x y
  simp [point,eval,FlatAnchor.dot,mul_add,sum_add_distrib]
  ring

def allArgs (z : Total H F h m b) : Word K (Label p) m b
  | .inl (i,k) => P.args (a i) (point c i z) k
  | .inr j => testArgs (z.2.2 j)

omit [Module (ZMod p) H] in
theorem affine_args : Aff (P.allArgs (b:=b) c a) := by
  intro x y
  funext i
  rcases i with ⟨i,k⟩|j
  · exact congrFun (((P.affine (a i)).comp (affine_point c i)) x y) k
  · funext k
    fin_cases k <;> simp [allArgs,testArgs]

def factorAll (z : Total H F h m b) : ℂ :=
  (∏ i, P.weight (a i) (point c i z)) * ∏ _ : Fin b, ((p:ℂ)*p)⁻¹

omit [Module (ZMod p) H] in
theorem path_form : Form p (P.factorAll (b:=b) c a) := by
  apply Form.mul _ (Form.const _ _)
  apply Form.prod
  intro i _
  exact (P.quadratic (a i)).pull (affine_point c i)

def corr (q : Controls F h) := ∏ i, P.correction (a i) (eval (c i) q)

omit [Module (ZMod p) H] in
theorem eval_path (e : Word K (Label p) m b) (x : Screen F h m) :
    program s U c a e x.1 x.2.1 x.2.2 =
    P.corr c a x.1 * ∑ y : Aux H F m b, P.factorAll c a (x,y)*basis e (P.allArgs c a (x,y)) := by
  have ta (u : Label p) : (s.accept u:ℂ) =
      ∑ z : Pair F, ((p:ℂ)*p)⁻¹*leaf u (testArgs z) := by
    rw [← mul_sum,test_sum,Schedule.accept,P.tests]
    have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    split
    · rw [Complex.ofReal_one,inv_mul_cancel₀ (mul_ne_zero hp hp)]
    · simp
  have acc : (s.acceptAll e:ℂ) = ∑ z : Fin b → Pair F,
      ∏ j, ((p:ℂ)*p)⁻¹*leaf (e (.inr j)) (testArgs (z j)) := by
    simp only [Schedule.acceptAll,Complex.ofReal_prod,ta]
    exact Fintype.prod_sum (κ:=fun _ => Pair F) _
  rw [program,acc]
  simp only [P.equation,prod_mul_distrib]
  rw [Fintype.prod_sum (κ:=fun _ => H)]
  rw [mul_comm, mul_assoc, sum_mul_sum,Fintype.sum_prod_type]
  congr 1
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  unfold factorAll
  unfold basis
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [localWord,point,allArgs,prod_mul_distrib]
  ring

theorem propagate (w : Word K (Label p) m b → ℂ) (hw : Form p (wave w)) :
    ∃ f : Screen F h m → ℂ, Form p f ∧
      ∀ q x z, (∑ e, w e * program s U c a e q x z) = P.corr c a q * f (q,x,z) := by
  have h := ((P.path_form (b:=b) c a).mul (hw.pull (P.affine_args c a))).marginal
  refine ⟨_,h,?_⟩
  intro q x z
  simp only [P.eval_path c a _ (q,x,z),wave,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro e _
  ring

end Paths
end
end Planar
#print axioms Planar.Paths.propagate
