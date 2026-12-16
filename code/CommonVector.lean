/- Tensor assembly of the separate real eigenvalue witnesses.
   Different operator dimensions are allowed. -/
import Lift
open Matrix Finset ComplexConjugate
namespace Catalytic
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (d : I → Type)
  [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]

abbrev Register := ∀ i, d i

def place (i : I) (A : Matrix (d i) (d i) ℂ) : Matrix (Register d) (Register d) ℂ :=
  Matrix.of (fun x y => if ∀ k, k ≠ i → y k=x k then A (x i) (y i) else 0)

def product (v : ∀ i, d i → ℂ) (x : Register d) := ∏ i, v i (x i)

omit [DecidableEq I] [∀ i, DecidableEq (d i)] in
theorem product_ne (v : ∀ i, d i → ℂ) (nv : ∀ i, v i ≠ 0) : product d v ≠ 0 := by
  have h (i : I) : ∃ a, v i a ≠ 0 := by
    by_contra! e
    exact nv i (funext e)
  choose a ha using h
  exact fun p => prod_ne_zero_iff.mpr (fun i _ => ha i) (congrFun p a)

theorem site_action (i : I) (A : Matrix (d i) (d i) ℂ) (v : ∀ i, d i → ℂ)
    (z : ℂ) (h : A *ᵥ v i = z • v i) :
    place d i A *ᵥ product d v = z • product d v := by
  funext x
  let u (j : d i) : Register d := Function.update x i j
  let P := ∏ k ∈ univ.erase i, v k (x k)
  have eq (j : d i) : product d v (u j) = P * v i j := by
    unfold product
    rw [← prod_erase_mul univ _ (mem_univ i)]
    have H : (∏ k ∈ univ.erase i, v k (u j k)) = P := by
      apply prod_congr rfl
      intro k hk
      unfold u; rw [Function.update_of_ne (mem_erase.mp hk).1]
    rw [H]; unfold u; rw [Function.update_self]
  have inj : Function.Injective u := by
    intro j k e
    simpa [u] using congrFun e i
  have s (j : d i) : place d i A x (u j) = A (x i) j := by
    have r (k : I) (hk : k ≠ i) : u j k = x k := Function.update_of_ne hk j x
    rw [place,Matrix.of_apply,if_pos r]; unfold u; rw [Function.update_self]
  change (∑ y, place d i A x y * product d v y) = z * product d v x
  rw [← sum_subset (s₁:=univ.image u) (subset_univ _) ?_,sum_image inj.injOn]
  · simp only [eq,s]
    have e : ∑ j, A (x i) j * v i j = z*v i (x i) := congrFun h (x i)
    have hx : product d v x=P*v i (x i) := (prod_erase_mul univ (fun k => v k (x k))
      (mem_univ i)).symm
    rw [hx]
    simp_rw [mul_left_comm _ P]
    rw [← mul_sum,e]
  · intro y _ hy
    have no : ¬∀ k, k ≠ i → y k=x k := by
      intro h'
      apply hy
      refine mem_image.mpr ⟨y i,mem_univ _,?_⟩
      funext k
      by_cases hk : k=i
      · subst k; simp [u]
      · unfold u; rw [Function.update_of_ne hk,h' k hk]
    simp [place,no]

omit [∀ i, Fintype (d i)] in
theorem site_star (i : I) (A : Matrix (d i) (d i) ℂ) :
    (place d i A)ᴴ = place d i Aᴴ := by
  ext x y
  have e : (∀ k, k ≠ i → x k=y k) ↔ ∀ k, k ≠ i → y k=x k :=
    ⟨fun h k n => (h k n).symm,fun h k n => (h k n).symm⟩
  simp only [place,conjTranspose_apply,Matrix.of_apply,e]
  split <;> simp

theorem site_linear (i j : I) (A : Matrix (d i) (d i) ℂ) (B : Matrix (d j) (d j) ℂ)
    (v : ∀ k, d k → ℂ) (a b ζ : ℂ) (ea : A *ᵥ v i = a • v i)
    (eb : B *ᵥ v j = b • v j) (sa : Aᴴ=A) (sb : Bᴴ=B)
    (ra : conj a=a) (rb : conj b=b) :
    let T := place d i A + ζ • place d j B
    T *ᵥ product d v = (a+ζ*b) • product d v ∧
    Tᴴ *ᵥ product d v = conj (a+ζ*b) • product d v := by
  dsimp only
  rw [conjTranspose_add,conjTranspose_smul,site_star,site_star,sa,sb,map_add,map_mul,ra,rb]
  simp only [add_mulVec,smul_mulVec,site_action d i A v a ea,site_action d j B v b eb,
    add_smul,smul_smul,Complex.star_def,and_self]

end
end Catalytic
#print axioms Catalytic.site_linear

