/- Fourth moment for all quadratic Fourier bases. We use the
   autocorrelation of a chirped vector and apply exact Parseval twice. -/
import SquareGraph
open PrimeFourier DirectFilter Finset ComplexConjugate

namespace Chirp
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable (χ : AddChar (ZMod p) ℂ) (prim : χ.IsPrimitive)

def size (f : (ZMod p) → ℂ) : ℝ := ∑ i, ‖f i‖^2

def squarePhase (a : (ZMod p)) (f : (ZMod p) → ℂ) (y : (ZMod p)) := χ (y^2*a)*f y

def vector (f : (ZMod p) → ℂ) (a : (ZMod p)) := four χ (squarePhase χ a f)

def corr (f : (ZMod p) → ℂ) (h : (ZMod p)) := ∑ y, conj (f y)*f (y+h)

theorem corr_zero (f : (ZMod p) → ℂ) : corr f 0 = (size f : ℂ) := by
  simp [corr,size,Complex.ofReal_sum,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]

theorem autocorrelation (g : (ZMod p) → ℂ) (k : (ZMod p)) :
    four χ (corr g) k = (‖four χ g k‖^2 : ℝ) := by
  rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  simp only [four,corr,map_sum,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine Finset.sum_congr rfl ?_
  intro y _
  apply Fintype.sum_equiv (Equiv.addLeft y)
  intro h
  simp only [Equiv.coe_addLeft,map_mul,← AddChar.map_neg_eq_conj]
  have e : χ (h*k) = χ (-(y*k))*χ ((y+h)*k) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [e]
  ring

theorem quadratic_corr (f : (ZMod p) → ℂ) (h a : (ZMod p)) :
    corr (squarePhase χ a f) h =
      ∑ y, χ (((y+h)^2-y^2)*a) * (conj (f y)*f (y+h)) := by
  unfold corr squarePhase
  refine sum_congr rfl ?_
  intro y _
  rw [map_mul,← AddChar.map_neg_eq_conj,sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul]
  ring

theorem size_chirp (f : (ZMod p) → ℂ) (a : (ZMod p)) :
    size (squarePhase χ a f) = size f := by simp [size,squarePhase]

include prim
theorem size_basis (f : (ZMod p) → ℂ) (a : (ZMod p)) : size (vector χ f a) = p * size f := by
  have e := Coherent.fourier_energy χ prim id Function.injective_id (squarePhase χ a f)
  rw [ZMod.card] at e
  rw [← size_chirp χ f a]
  exact e

theorem fourth_basis (f : (ZMod p) → ℂ) (a : (ZMod p)) :
    ∑ k, (‖vector χ f a k‖^2)^2 =
      (p:ℝ)*∑ h, ‖corr (squarePhase χ a f) h‖^2 := by
  have h := Coherent.fourier_energy χ prim id Function.injective_id
    (corr (squarePhase χ a f))
  rw [ZMod.card] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl ?_
  intro k _
  change (‖four χ (squarePhase χ a f) k‖^2)^2 =
      ‖four χ (corr (squarePhase χ a f)) k‖^2
  rw [autocorrelation,Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

theorem corr_fiber (f : (ZMod p) → ℂ) (odd : (2:(ZMod p)) ≠ 0)
    (h : (ZMod p)) (hn : h ≠ 0) :
    ∑ a, ‖corr (squarePhase χ a f) h‖^2 =
       p * ∑ y, ‖f y‖^2 * ‖f (y+h)‖^2 := by
  have inj : Function.Injective (fun y : (ZMod p) => (y+h)^2-y^2) := by
    intro x y e
    have v : 2*h*(x-y)=0 := by linear_combination e
    exact sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_left (mul_ne_zero odd hn))
  have e := Coherent.fourier_energy χ prim _ inj (fun y => conj (f y) * f (y+h))
  simpa [quadratic_corr,ZMod.card,mul_pow] using e

theorem fourth (f : (ZMod p) → ℂ) (odd : (2:(ZMod p)) ≠ 0) :
    ∑ a, ∑ k, (‖vector χ f a k‖^2)^2 =
      (p:ℝ)^2 * (2*(size f)^2 - ∑ y, (‖f y‖^2)^2) := by
  let W (h : (ZMod p)) := ∑ y, ‖f y‖^2 * ‖f (y+h)‖^2
  have tot : ∑ h, W h = (size f)^2 := by
    dsimp [W]
    rw [sum_comm]
    have tr (y : (ZMod p)) : ∑ h, ‖f (y+h)‖^2 = size f :=
      Equiv.sum_comp (Equiv.addLeft y) (fun h => ‖f h‖^2)
    simp only [← mul_sum,tr,← sum_mul]
    exact (sq (size f)).symm
  have diag : W 0 = ∑ y, (‖f y‖^2)^2 := by simp [W,← sq]
  have off := sum_erase_add univ W (mem_univ 0)
  rw [tot,diag] at off
  have h0 : ∑ a, ‖corr (squarePhase χ a f) 0‖^2 = p * (size f)^2 := by
    simp [corr_zero,size_chirp,ZMod.card]
  simp only [fourth_basis χ prim,← mul_sum]
  rw [sum_comm,← sum_erase_add _ _ (mem_univ (0:(ZMod p))),h0]
  have ne : ∑ h ∈ univ.erase (0:(ZMod p)), ∑ a, ‖corr (squarePhase χ a f) h‖^2 =
      p * ∑ h ∈ univ.erase (0:(ZMod p)), W h := by
    rw [mul_sum]
    exact sum_congr rfl (fun h hh => corr_fiber χ prim f odd h (mem_erase.mp hh).1)
  rw [ne,eq_sub_of_add_eq off]
  ring


omit prim in
theorem support_cs (f : (ZMod p) → ℂ) :
    (size f)^2 ≤ ((support f).card : ℝ) * ∑ i, (‖f i‖^2)^2 := by
  let A (i : (ZMod p)) : ℝ := if f i ≠ 0 then 1 else 0
  have v := sum_mul_sq_le_sq_mul_sq univ A (fun i => ‖f i‖^2)
  have eq (i : (ZMod p)) : A i * ‖f i‖^2 = ‖f i‖^2 := by
    by_cases h : f i = 0 <;> simp [A,h]
  have e2 (i : (ZMod p)) : A i ^ 2 = if f i ≠ 0 then 1 else 0 := by
    by_cases h : f i = 0 <;> simp [A,h]
  simpa only [size,eq,e2,Finset.sum_boole,support] using v

theorem large_support (f : (ZMod p) → ℂ) (hn : f ≠ 0) (odd : (2:(ZMod p)) ≠ 0) :
    ∃ a, p < 2 * (support (vector χ f a)).card := by
  have pos : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨j,hj⟩ : ∃ j, f j ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  have diag : 0 < ∑ i, (‖f i‖^2)^2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ j,by positivity⟩
  by_contra! h
  have e (a : (ZMod p)) : 2 * (p * size f)^2 ≤
      p * ∑ k, (‖vector χ f a k‖^2)^2 := by
    have le := support_cs (vector χ f a)
    rw [size_basis χ prim] at le
    have ha : 2 * ((support (vector χ f a)).card:ℝ) ≤ p := by exact_mod_cast h a
    calc
      _ ≤ 2 * (((support (vector χ f a)).card:ℝ) * ∑ k, (‖vector χ f a k‖^2)^2) :=
        mul_le_mul_of_nonneg_left le (by norm_num)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ha (sum_nonneg fun _ _ => sq_nonneg _)
  have tot := sum_le_sum (s := univ) (fun a _ => e a)
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,← mul_sum,fourth χ prim _ odd] at tot
  nlinarith [mul_pos (pow_pos pos 3) diag]

end
end Chirp
