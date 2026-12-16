/- Extend the Gram identity to arbitrary (possibly entangled) inputs. -/
import RegisterComplete
open Finset RankTransfer ComplexConjugate
namespace RegisterPath
noncomputable section
open scoped Classical
variable {V A : Type} [Fintype V] [Fintype A] {n : ℕ}

def box (f : Fin n → V → ℂ) (s : Fin n → V) := ∏ i, f i (s i)
def spike (s : Fin n → V) (i : Fin n) (v : V) : ℂ := if s i = v then 1 else 0

theorem box_inner (f h : Fin n → V → ℂ) :
    bracket (box f) (box h) = ∏ i, bracket (f i) (h i) := by
  simp only [bracket,box,map_prod,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => V)
    (fun i v => conj (f i v)*h i v)).symm

theorem coordinates (s : Fin n → V) (v : (Fin n → V) → ℂ) :
    bracket (box (spike s)) v = v s := by
  have h (t : Fin n → V) : box (spike s) t = if s=t then 1 else 0 := by
    by_cases he : s=t
    · subst t; simp [box,spike]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
      rw [if_neg he]
      exact prod_eq_zero (mem_univ i) (by simp [spike,hi])
  simp [bracket,h,apply_ite conj]

theorem flip_inner (x y : A → ℂ) : bracket x y = conj (bracket y x) := by
  simp only [bracket,map_sum,map_mul,starRingEnd_self_apply,mul_comm]

def linearize (H : (Fin n → V → ℂ) → A → ℂ) :
    ((Fin n → V) → ℂ) →ₗ[ℂ] (A → ℂ) where
  toFun v a := ∑ s, v s * H (spike s) a
  map_add' x y := by ext a; simp [add_mul,sum_add_distrib]
  map_smul' r x := by ext a; simp [mul_sum,mul_assoc]

theorem expansion (H : (Fin n → V → ℂ) → A → ℂ)
    (v : (Fin n → V) → ℂ) (w : A → ℂ) :
    bracket (linearize H v) w = ∑ s, conj (v s)*bracket (H (spike s)) w := by
  simp only [linearize,LinearMap.coe_mk,AddHom.coe_mk,bracket,map_sum,map_mul,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [sum_comm]

variable (H : (Fin n → V → ℂ) → A → ℂ)
    (e : ∀ f k, bracket (H f) (H k) = ∏ i, bracket (f i) (k i))
include e

theorem mixed (v : (Fin n → V) → ℂ) (f : Fin n → V → ℂ) :
    bracket (linearize H v) (H f) = bracket v (box f) := by
  rw [expansion]
  exact sum_congr rfl (fun s _ => by rw [e,← box_inner,coordinates])

theorem isometry (v w : (Fin n → V) → ℂ) :
    bracket (linearize H v) (linearize H w) = bracket v w := by
  rw [expansion]
  refine sum_congr rfl (fun s _ => ?_)
  rw [flip_inner (H _),mixed H e,← flip_inner,coordinates]

theorem on_product (f : Fin n → V → ℂ) : linearize H (box f) = H f := by
  have d : distanceSq (linearize H (box f)) (H f) = 0 := by
    rw [distance_eq,mass_re,mass_re,isometry H e,mixed H e,e,box_inner]
    ring
  ext i
  have l := single_le_sum (s:=univ) (f:=fun j => ‖(linearize H (box f) - H f) j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  change _ ≤ distanceSq _ _ at l
  rw [d] at l
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm l (sq_nonneg _))))

end
end RegisterPath
#print axioms RegisterPath.isometry
#print axioms RegisterPath.on_product
