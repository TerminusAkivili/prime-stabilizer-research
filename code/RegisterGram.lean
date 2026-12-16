/- Complete a selected path, keeping the rejected vectors. The
   Gram identity holds on arbitrary pairs of product inputs, with
   a separate vector at each site. -/
import RegisterCompile
import Mathlib.Algebra.BigOperators.Fin
open Finset RankTransfer ComplexConjugate
namespace RegisterPath
noncomputable section
variable {V A B C : Type} [Fintype V] [Fintype A] [Fintype B] [Fintype C]
variable {m n : ℕ}

def join (x : A → ℂ) (y : B → ℂ) : A ⊕ B → ℂ := Sum.elim x y
def outer (x : A → ℂ) (y : B → ℂ) (a : A × B) := x a.1 * y a.2

theorem joined (x y : A → ℂ) (u v : B → ℂ) :
    bracket (join x u) (join y v) = bracket x y + bracket u v := by
  simp [bracket,join,Fintype.sum_sum_type]

theorem paired (x y : A → ℂ) (u v : B → ℂ) :
    bracket (outer x u) (outer y v) = bracket x y * bracket u v := by
  unfold bracket outer
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [map_mul]; ring

theorem level (A : Type) [Fintype A] [Nonempty A] :
    bracket (fun _ : A => normal A) (fun _ => normal A) = 1 := by
  simp only [bracket,Complex.conj_mul',sum_const,card_univ,nsmul_eq_mul]
  rw [mul_comm]
  exact_mod_cast normal_sq A

/-- Residue remaining after projection onto a unit vector t. -/
def residual (t x : B → ℂ) (b : B) := x b - t b * bracket t x

theorem split_projection (t : B → ℂ) (unit : bracket t t = 1) (x y : B → ℂ) :
    conj (bracket t x) * bracket t y +
      bracket (residual t x) (residual t y) = bracket x y := by
  have flip : bracket x t = conj (bracket t x) := by
    simp only [bracket,map_sum,map_mul,starRingEnd_self_apply,mul_comm]
  have h (r s : ℂ) : bracket (fun i => x i-t i*r) (fun i => y i-t i*s) =
      bracket x y - bracket x t * s - conj r * bracket t y + conj r * bracket t t * s := by
    simp only [bracket,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    rw [map_sub,map_mul]; ring
  unfold residual
  rw [h,flip,unit]
  ring

structure Full (V A : Type) [Fintype V] [Fintype A] (n : ℕ) (g : (V → ℂ) → A → ℂ) where
  R : Type
  [size : Fintype R]
  ok : (Fin n → V → ℂ) → A → ℂ
  bad : (Fin n → V → ℂ) → R → ℂ
  diagonal : ∀ f, ok (fun _ => f) = g f
  gram : ∀ f h, bracket (ok f) (ok h) + bracket (bad f) (bad h) =
    ∏ i, bracket (f i) (h i)
attribute [instance] Full.size

variable {g : (V → ℂ) → A → ℂ} {h : (V → ℂ) → B → ℂ}

def parallel (X : Full V A m g) (Y : Full V B n h) :
    Full V (A × B) (m+n) (fun f => outer (g f) (h f)) where
  R := (X.R × (B ⊕ Y.R)) ⊕ (A × Y.R)
  ok f := outer (X.ok (fun i => f (Fin.castAdd n i))) (Y.ok (fun i => f (Fin.natAdd m i)))
  bad f :=
    let l := fun i => f (Fin.castAdd n i)
    let r := fun i => f (Fin.natAdd m i)
    join (outer (X.bad l) (join (Y.ok r) (Y.bad r))) (outer (X.ok l) (Y.bad r))
  diagonal f := by rw [X.diagonal,Y.diagonal]
  gram f w := by
    rw [Fin.prod_univ_add,← X.gram (fun i => f (Fin.castAdd n i))
      (fun i => w (Fin.castAdd n i)),← Y.gram (fun i => f (Fin.natAdd m i))
      (fun i => w (Fin.natAdd m i))]
    simp only [joined,paired]
    ring

def next (X : Full V A m g) (U : (A → ℂ) → B → ℂ)
    (iso : ∀ v w, bracket (U v) (U w) = bracket v w) :
    Full V B m (fun f => U (g f)) where
  R := X.R
  ok f := U (X.ok f)
  bad := X.bad
  diagonal f := by rw [X.diagonal]
  gram f w := by rw [iso,X.gram]

def take (X : Full V (A × B) m g') (t : B → ℂ) (ht : bracket t t = 1) :
    Full V A m (fun f a => bracket t (fun b => g' f (a,b))) where
  R := X.R ⊕ (A × B)
  ok f a := bracket t (fun b => X.ok f (a,b))
  bad f := join (X.bad f) (fun z => residual t (fun b => X.ok f (z.1,b)) z.2)
  diagonal f := by rw [X.diagonal]
  gram f w := by
    rw [joined,← X.gram f w,add_comm (bracket (X.bad f) (X.bad w)),← add_assoc]
    congr 1
    unfold bracket
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,← Finset.sum_add_distrib]
    exact sum_congr rfl (fun i _ => split_projection t ht (fun b => X.ok f (i,b))
      (fun b => X.ok w (i,b)))

end
end RegisterPath
