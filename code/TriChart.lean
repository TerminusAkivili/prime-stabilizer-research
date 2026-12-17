import PlanarFour
import GaussRay
open Finset Real
open scoped Classical
namespace Planar
noncomputable section

abbrev Tri (A B C : Type) := A × B × C → ℂ

def times3 {A B C D E G : Type} (T : Tri A B C) (U : Tri D E G) :
    Tri (A × D) (B × E) (C × G) :=
  fun x => T (x.1.1,x.2.1.1,x.2.2.1) * U (x.1.2,x.2.1.2,x.2.2.2)

def picked {A B C D E G : Type} (T : Tri A B C) (a : D → A) (b : E → B)
    (c : G → C) (f : D → ℂ) (g : E → ℂ) (h : G → ℂ) : Tri D E G :=
  fun x => f x.1*g x.2.1*h x.2.2*T (a x.1,b x.2.1,c x.2.2)

def unitEntry {A : Type} (x y : A) : ℂ := if x=y then 1 else 0

def spread {I A B C : Type} [Fintype I] (a : I → A → ℂ) (b : I → B → ℂ)
    (c : I → C → ℂ) : Tri A B C := fun x => ∑ i, a i x.1 * b i x.2.1 * c i x.2.2

def emit {I A B C : Type} [Fintype I] (a : I → A) (b : I → B) (c : I → C) : Tri A B C :=
  spread (fun i => unitEntry (a i)) (fun i => unitEntry (b i)) (fun i => unitEntry (c i))

def Corner.charge (u : Corner) (a b c : ℝ) := (u.x*a+u.x*b+(1-u.x)*c)/(1+u.x)

def fee (P : Prop) (r : ℝ) : ℝ := if P then r else 0

/-- Ordinary rules at one triangle. The value is the exponential of cost
divided by the actual half perimeter. The diagonal inequality includes
the inactive legs: an unused leg pays zero. With two or three active
legs this is exactly their segment length or half perimeter; with only
one it is an upper bound. The local rule on an emitted tensor replaces
every basis vector by an arbitrary vector. -/
structure ThreeChart (u : Corner) where
  val : {A B C : Type} → [Fintype A] → [Fintype B] → [Fintype C] → Tri A B C → ℝ
  pos : ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (T : Tri A B C), 0 ≤ val T
  sum : ∀ {I A B C : Type} [Fintype A] [Fintype B] [Fintype C] (s : Finset I)
    (T : I → Tri A B C), val (∑ i ∈ s, T i) ≤ ∑ i ∈ s, val (T i)
  tensor : ∀ {A B C D E G : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype E] [Fintype G] (T : Tri A B C) (U : Tri D E G),
    val (times3 T U) = val T * val U
  pull : ∀ {A B C D E G : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype E] [Fintype G] (T : Tri A B C) (a : D → A) (b : E → B)
    (c : G → C) (f : D → ℂ) (g : E → ℂ) (h : G → ℂ),
    val (picked T a b c f g h) ≤ val T
  transform : ∀ {I A B C D E G : Type} [Fintype I] [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype E] [Fintype G] (a : I → A) (b : I → B) (c : I → C)
    (f : A → D → ℂ) (g : B → E → ℂ) (h : C → G → ℂ),
    val (spread (f ∘ a) (g ∘ b) (h ∘ c)) ≤ val (emit a b c)
  diagonal : ∀ {I A B C : Type} [Fintype I] [Nonempty I] [Fintype A] [Fintype B] [Fintype C]
    (f : I → A → ℂ) (g : I → B → ℂ) (h : I → C → ℂ) (P Q R : Prop),
    (¬P → ∀ i j, f i=f j) → (¬Q → ∀ i j, g i=g j) → (¬R → ∀ i j, h i=h j) →
    val (spread f g h) ≤ exp (u.charge (fee P (dim I)) (fee Q (dim I)) (fee R (dim I)))

variable {u : Corner} {A B C I J : Type} [Fintype A] [Fintype B] [Fintype C]
  [Fintype I] [Fintype J] (P : ThreeChart u)

theorem Corner.inc (u : Corner) {a b c d e f : ℝ} (ha : a ≤ d) (hb : b ≤ e) (hc : c ≤ f) :
    u.charge a b c ≤ u.charge d e f := by
  have hx := u.hx
  exact div_le_div_of_nonneg_right (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left ha hx.le) (mul_le_mul_of_nonneg_left hb hx.le))
    (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr u.horiz))) (by positivity)

theorem Corner.charge_add (u : Corner) (a b c d e f : ℝ) :
    u.charge a b c + u.charge d e f = u.charge (a+d) (b+e) (c+f) := by
  unfold charge
  ring

@[simp] theorem Corner.equal (u : Corner) (r : ℝ) : u.charge r r r = r := by
  have h : 1+u.x ≠ 0 := by linarith [u.hx]
  rw [charge,div_eq_iff h]
  ring

theorem ThreeChart.zero : P.val (0 : Tri A B C) = 0 := by
  apply le_antisymm _ (P.pos _)
  simpa using P.sum (∅ : Finset Unit) (fun _ => (0 : Tri A B C))

omit [Fintype A] [Fintype B] [Fintype C] in
theorem emit_equiv (e : I ≃ J) (a : I → A) (b : I → B) (c : I → C)
    (d : J → A) (f : J → B) (g : J → C)
    (hd : ∀ i, a i=d (e i)) (hf : ∀ i, b i=f (e i)) (hg : ∀ i, c i=g (e i)) :
    emit a b c = emit d f g := by
  funext x
  apply Fintype.sum_equiv e
  intro i
  simp only [hd,hf,hg]

theorem ThreeChart.merge [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (a : I → A) (b : I → B) (c : I → C) (d : J → A) (e : J → B) (f : J → C) :
    P.val (emit (fun x : I × J => a x.1+d x.2) (fun x => b x.1+e x.2)
      (fun x => c x.1+f x.2)) ≤ P.val (emit a b c) * P.val (emit d e f) := by
  let l (x : I × J) := (a x.1,d x.2)
  let r (x : I × J) := (b x.1,e x.2)
  let s (x : I × J) := (c x.1,f x.2)
  have eq : emit l r s = times3 (emit a b c) (emit d e f) := by
    funext x
    simp only [emit,spread,times3,Fintype.sum_prod_type,sum_mul_sum,l,r,s]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    have h {D : Type} (w z : D × D) :
        unitEntry w z = unitEntry w.1 z.1 * unitEntry w.2 z.2 := by
      by_cases hw : w.1=z.1 <;> simp [unitEntry,Prod.ext_iff,hw]
    rw [h,h (D:=B),h (D:=C)]
    ring
  rw [← P.tensor,← eq]
  exact P.transform l r s (fun z => unitEntry (z.1+z.2)) (fun z => unitEntry (z.1+z.2))
    (fun z => unitEntry (z.1+z.2))

end
end Planar
#print axioms Planar.ThreeChart.merge
