/- Normalized stabilizer operations for the extraction theorem.
   A path retains one outcome of each measurement. The other outcomes
   terminate the attempt. Independent tensor inputs consume disjoint
   sets of copies. Registers are finite vector spaces over ZMod p. -/
import UniformMenu
open Finset Postselect RankTransfer
namespace RegisterPath
noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
variable {A B : Type} [AddCommGroup A] [Module (ZMod p) A] [Fintype A]
    [AddCommGroup B] [Module (ZMod p) B] [Fintype B]

def normal (A : Type) [Fintype A] : ℂ :=
  ((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ)

theorem normal_sq (A : Type) [Fintype A] [Nonempty A] :
    ‖normal A‖^2 * (Fintype.card A : ℝ) = 1 := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by positivity
  rw [normal,Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,
      Real.sq_sqrt (by positivity),inv_mul_cancel₀ h]

theorem normal_ne (A : Type) [Fintype A] [Nonempty A] : normal A ≠ 0 := by
  intro h
  have k := normal_sq A
  simp [h] at k

def Aff (p : ℕ) [Fact p.Prime] {A B : Type} [AddCommGroup A] [Module (ZMod p) A]
    [AddCommGroup B] [Module (ZMod p) B] (L : A → B) :=
  ∀ x y : A, ∀ t : ZMod p, L (t • x + (1-t) • y) = t • L x + (1-t) • L y

/-- The two selected bras are the zero outcomes in the computational
    and Fourier bases. A shift is a reversible controlled translation,
    written by pulling the amplitude back along the permutation. -/
inductive Steps (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] : {A : Type} → [AddCommGroup A] → [Module (ZMod p) A] →
     [Fintype A] → ℕ → ((V → ℂ) → A → ℂ) → Prop
  | input : Steps p V 1 (fun f => f)
  | uniform {A : Type} [AddCommGroup A] [Module (ZMod p) A] [Fintype A] :
      Steps p V 0 (fun _ (_ : A) => normal A)
  | zero : Steps p V 0 (fun _ (x : ZMod p) => if x = 0 then 1 else 0)
  | parallel {A B : Type} [AddCommGroup A] [Module (ZMod p) A] [Fintype A]
      [AddCommGroup B] [Module (ZMod p) B] [Fintype B]
      {m n : ℕ} {g : (V → ℂ) → A → ℂ} {h : (V → ℂ) → B → ℂ}
      (a : Steps p V m g) (b : Steps p V n h) :
      Steps p V (m+n) (fun f z => g f z.1 * h f z.2 : (V → ℂ) → A × B → ℂ)
  | shift {A B : Type} [AddCommGroup A] [Module (ZMod p) A] [Fintype A]
      [AddCommGroup B] [Module (ZMod p) B] [Fintype B]
      {m : ℕ} {g : (V → ℂ) → A × B → ℂ} (L : A → B)
      (affine : Aff p L) (a : Steps p V m g) :
      Steps p V m (fun f (z : A × B) => g f (z.1,z.2+L z.1))
  | phase {A : Type} [AddCommGroup A] [Module (ZMod p) A] [Fintype A]
      {m : ℕ} {g : (V → ℂ) → A → ℂ} (x y : A → ZMod p)
      (hx : Form x) (hy : Form y) (a : Steps p V m g) :
      Steps p V m (fun f z => ZMod.stdAddChar (x z * y z) * g f z)
  | select {A B : Type} [AddCommGroup A] [Module (ZMod p) A] [Fintype A]
      [AddCommGroup B] [Module (ZMod p) B] [Fintype B]
      {m : ℕ} {g : (V → ℂ) → A × B → ℂ} (a : Steps p V m g) :
      Steps p V m (fun f z => g f (z,0))
  | erase {A B : Type} [AddCommGroup A] [Module (ZMod p) A] [Fintype A]
      [AddCommGroup B] [Module (ZMod p) B] [Fintype B]
      {m : ℕ} {g : (V → ℂ) → A × B → ℂ} (a : Steps p V m g) :
      Steps p V m (fun f z => normal B * ∑ b, g f (z,b))

theorem erase_bound {I : Type} [Fintype I] [Nonempty I] (v : I → ℂ) :
    ‖normal I * ∑ b, v b‖^2 ≤ mass v := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun b => ‖v b‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  have k := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ v) 2).trans h
  rw [norm_mul,mul_pow]
  refine (mul_le_mul_of_nonneg_left k (sq_nonneg _)).trans ?_
  rw [← mul_assoc,normal_sq,one_mul]
  exact le_rfl

theorem bound {n : ℕ} {g : (V → ℂ) → A → ℂ} (a : Steps p V n g)
    (f : V → ℂ) : mass (g f) ≤ mass f ^ n := by
  induction a with
  | input => simp
  | @uniform A _ _ _ =>
    simp only [mass,sum_const,card_univ,nsmul_eq_mul,pow_zero]
    rw [mul_comm,normal_sq]
  | zero => simp [mass,apply_ite (fun z : ℂ => ‖z‖^2)]
  | @parallel A B _ _ _ _ _ _ m n g h a b ih jh =>
    rw [pow_add]
    have e := mul_le_mul ih jh (mass_nonneg _) (pow_nonneg (mass_nonneg _) _)
    refine le_trans ?_ e
    simp only [mass,Fintype.sum_prod_type,norm_mul,mul_pow,Finset.mul_sum,Finset.sum_mul]
    exact le_of_eq (sum_comm)
  | @shift A B _ _ _ _ _ _ m g L _ _ ih =>
    refine le_trans ?_ ih
    simp only [mass,Fintype.sum_prod_type]
    exact le_of_eq (sum_congr rfl (fun i _ =>
      Equiv.sum_comp (Equiv.addRight (L i)) (fun b => ‖g f (i,b)‖^2)))
  | phase x y _ _ _ ih =>
    simpa only [mass,norm_mul,AddChar.norm_apply,one_mul] using ih
  | @select A B _ _ _ _ _ _ m g _ ih =>
    refine le_trans ?_ ih
    simp only [mass,Fintype.sum_prod_type]
    exact sum_le_sum (fun i _ => single_le_sum (f:=fun j : B => ‖g f (i,j)‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ 0))
  | @erase A B _ _ _ _ _ _ m g _ ih =>
    refine le_trans ?_ ih
    simp only [mass,Fintype.sum_prod_type]
    exact sum_le_sum (fun i _ => erase_bound (fun b => g f (i,b)))

end
end RegisterPath
#print axioms RegisterPath.bound
