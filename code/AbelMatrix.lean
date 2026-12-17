import AbelJoint
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Fidelity (joint power)

abbrev Op (X Y : Type) := (X → ℂ) →ₗ[ℂ] (Y → ℂ)
def matrix {I J : Type} (A : Op I J) (t : I × J) := A (point t.1) t.2

omit [AddCommGroup X] in
theorem delta_sum (f : X → ℂ) : ∑ x, f x • point x=f := by
  funext y
  simp [sum_apply,point,mul_ite]

omit [AddCommGroup X] [AddCommGroup Y] [Fintype Y] in
theorem matrix_op (A : Op X Y) : kernel (matrix A)=A := by
  apply LinearMap.ext;intro f;funext y
  have e : A f = ∑ x, f x • A (point x) := by
    conv_lhs => rhs;rw [← delta_sum f]
    rw [map_sum];simp
  change ∑ x, _ = A f y
  rw [e]
  simp [sum_apply,matrix,mul_comm]

omit [AddCommGroup X] [AddCommGroup Y] [Fintype Y] in
theorem op_matrix (K : X × Y → ℂ) : matrix (kernel K)=K := by
  funext t
  simp [matrix,kernel,point,mul_ite]

theorem Safe.matrix_ray {A : Op X Y} (h : Safe A) (ne : matrix A ≠ 0) :
    Ray (matrix A) := by
  have k : along A (bell X) ≠ 0 := by
    intro e
    apply ne
    exact funext fun t => congrFun e (t.2,t.1)
  exact (h.choi k).swap

theorem safe_of_matrix {A : Op X Y} (h : matrix A≠0 → Ray (matrix A)) : Safe A := by
  rw [← matrix_op A]
  by_cases t : matrix A =0
  · rw [t]
    intro W _ _ f _ hn
    exact False.elim (hn (by funext z;simp [along,kernel]))
  exact safe_kernel (h t)

variable {I : Type} [Fintype I] {V W : I → Type}
  [∀ i,AddCommGroup (V i)] [∀ i,Fintype (V i)]
  [∀ i,AddCommGroup (W i)] [∀ i,Fintype (W i)]

def together {I : Type} [Fintype I] {V W : I → Type} [∀ i,Fintype (V i)]
    (A : ∀ i, Op (V i) (W i)) : Op (∀ i,V i) (∀ i,W i) :=
  kernel (fun t => ∏ i, matrix (A i) (t.1 i,t.2 i))

omit [∀ i,AddCommGroup (V i)] [∀ i,AddCommGroup (W i)] [∀ i,Fintype (W i)] in
theorem together_on (A : ∀ i, Op (V i) (W i)) (f : ∀ i, V i → ℂ) :
    together A (joint f) = joint (fun i => A i (f i)) := by
  funext y
  change ∑ x : ∀ i,V i, (∏ i, matrix (A i) (x i,y i))*(∏ i, f i (x i)) = _
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=V) (fun i x => matrix (A i) (x,y i)*f i x)]
  exact prod_congr rfl (fun i _ => congrFun (congrArg (fun a : Op (V i) (W i) => a (f i))
    (matrix_op (A i))) (y i))

theorem together_safe (A : ∀ i, Op (V i) (W i)) (h : ∀ i, Safe (A i)) :
    Safe (together A) := by
  apply safe_of_matrix
  rw [together,op_matrix]
  intro ne
  have non (i : I) : matrix (A i)≠0 := by
    intro k
    apply ne
    funext t
    exact prod_eq_zero (mem_univ i) (congrFun k _)
  let e : ((∀ i,V i) × (∀ i,W i)) ≃+ (∀ i, V i × W i) :=
    { toFun := fun t i => (t.1 i,t.2 i)
      invFun := fun u => (fun i => (u i).1,fun i => (u i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact (ray_joint I _ (fun i => matrix (A i)) (fun i => (h i).matrix_ray (non i))).rename e

end
end AbelPauli
#print axioms AbelPauli.together_safe
#print axioms AbelPauli.together_on
