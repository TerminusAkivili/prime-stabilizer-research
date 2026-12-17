import PlanarInjection

/- Unnormalized prices on a rectangle of radius η. Throughout this file
a price means exp(cost/(η W)), including the value zero at the zero
tensor. The radius is left external to a chart. -/
open Finset Real RankTransfer
open scoped Classical
namespace Planar
noncomputable section

structure Corner where
  x : ℝ
  y : ℝ
  hx : 0 < x
  hy : 0 < y
  unit : x^2+y^2=1

namespace Corner

def wid (u : Corner) := 2*(u.x+u.y)
def loss (x u : Corner) := 1-x.x*u.x-x.y*u.y
def radius (x u : Corner) (η : ℝ) := sqrt (1-2*η*(1-loss x u)+η^2)

theorem width_pos (u : Corner) : 0 < u.wid := mul_pos (by norm_num) (add_pos u.hx u.hy)
theorem vert (u : Corner) : u.y ≤ 1 := by nlinarith [u.unit,sq_nonneg u.x]
theorem horiz (u : Corner) : u.x ≤ 1 := by nlinarith [u.unit,sq_nonneg u.y]
theorem width_ge (u : Corner) : 2 ≤ u.wid := by
  have hx := u.hx
  have hy := u.hy
  unfold wid
  nlinarith [u.unit,mul_pos hx hy]
theorem loss_nonneg (x u : Corner) : 0 ≤ loss x u := by
  unfold loss
  nlinarith [x.unit,u.unit,sq_nonneg (x.x-u.x),sq_nonneg (x.y-u.y)]
@[simp] theorem same (x : Corner) : loss x x = 0 := by unfold loss; nlinarith [x.unit]

theorem euclidean (x u : Corner) (η : ℝ) :
    radius x u η = sqrt ((x.x-η*u.x)^2 + (x.y-η*u.y)^2) := by
  unfold radius loss
  congr 1
  linear_combination -x.unit - η^2*u.unit

def place (x u : Corner) : Placement :=
  ⟨u.wid,u.width_pos,loss x u,loss_nonneg _ _⟩
end Corner

def dim (A : Type) [Fintype A] := log (Fintype.card A)

theorem dim_prod (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    dim (A × B) = dim A + dim B := by
  simp only [dim,Fintype.card_prod,Nat.cast_mul,log_mul (by positivity : (Fintype.card A:ℝ) ≠ 0)
    (by positivity : (Fintype.card B:ℝ) ≠ 0)]

@[simp] theorem dim_fun (I A : Type) [Fintype I] [DecidableEq I] [Fintype A] :
    dim (I → A) = Fintype.card I * dim A := by
  classical
  simp [dim,log_pow]

@[simp] theorem dim_unit : dim Unit = 0 := by simp [dim]
@[simp] theorem dim_zmod (p : ℕ) [Fact p.Prime] : dim (ZMod p) = log p := by simp [dim,ZMod.card]

abbrev Four (A B C D : Type) := A → B → C → D → ℂ
abbrev Three (A B C : Type) := A → B → C → ℂ

def times4 {A B C D E F G H : Type} (T : Four A B C D) (U : Four E F G H) :
    Four (A × E) (B × F) (C × G) (D × H) :=
  fun a b c d => T a.1 b.1 c.1 d.1 * U a.2 b.2 c.2 d.2

def direct (A B : Type) : Four A B A B := fun a b c d => if a=c ∧ b=d then 1 else 0
def reverseWire (A : Type) : Four A A A A := fun a b c d => if a=d ∧ b=c then 1 else 0

def copies4 {I A B C D : Type} [Fintype I] (T : I → Four A B C D) :
    Four (I → A) (I → B) (I → C) (I → D) := fun a b c d => ∏ i, T i (a i) (b i) (c i) (d i)

def pull4 {A B C D E F G H : Type} (T : Four A B C D)
    (a : E → A) (b : F → B) (c : G → C) (d : H → D)
    (f : E → ℂ) (g : F → ℂ) (h : G → ℂ) (i : H → ℂ) : Four E F G H :=
  fun r s t u => f r * g s * h t * i u * T (a r) (b s) (c t) (d u)

/-- Specializations of the ordinary spectral rules. The center may
prepare an arbitrary coefficient array and distribute the four indices
on separate wires. Pull is the subcase of local maps with at most one
nonzero entry in each row. -/
structure FourChart (u : Corner) where
  val : {A B C D : Type} → [Fintype A] → [Fintype B] → [Fintype C] → [Fintype D] →
      Four A B C D → ℝ
  pos : ∀ {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      (T : Four A B C D), 0 ≤ val T
  wires : ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B],
      val (direct A B) = exp (2*(dim A+dim B)/u.wid)
  reverse : ∀ (A : Type) [Fintype A] [Nonempty A],
      val (reverseWire A) = exp (4*u.y*dim A/u.wid)
  center : ∀ {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      (T : Four A B C D), val T ≤ exp ((dim A+dim B+dim C+dim D)/u.wid)
  subtract : ∀ {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      (T S : Four A B C D), val (T-S) ≤ val T + val S
  sum : ∀ {I A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      (s : Finset I) (T : I → Four A B C D), val (∑ i ∈ s, T i) ≤ ∑ i ∈ s, val (T i)
  tensor : ∀ {A B C D E F G H : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [Fintype E] [Fintype F] [Fintype G] [Fintype H] (T : Four A B C D) (U : Four E F G H),
      val (times4 T U) = val T * val U
  family : ∀ {I A B C D : Type} [Fintype I] [DecidableEq I]
      [Fintype A] [Fintype B] [Fintype C] [Fintype D] (T : I → Four A B C D),
      val (copies4 T) = ∏ i, val (T i)
  pull : ∀ {A B C D E F G H : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [Fintype E] [Fintype F] [Fintype G] [Fintype H] (T : Four A B C D)
      (a : E → A) (b : F → B) (c : G → C) (d : H → D)
      (f : E → ℂ) (g : F → ℂ) (h : G → ℂ) (i : H → ℂ),
      val (pull4 T a b c d f g h i) ≤ val T

variable {F Q : Type} {m : ℕ}

def zip (a b : Fin m → F) : Data F m := fun i => (a i,b i)

def pack (T : MatrixAt Q (Data F m)) :
    Four (Q × (Fin m → F)) (Fin m → F) (Q × (Fin m → F)) (Fin m → F) :=
  fun a b c d => T ((a.1,c.1),zip a.2 b,zip c.2 d)

def site (T : Kernel (Pair F)) : Four F F F F := fun a b c d => T (a,b) (c,d)

theorem packed_wire (Q F : Type) (m : ℕ) :
    pack (wire Q (Data F m)) = direct (Q × (Fin m → F)) (Fin m → F) := by
  funext a b c d
  have eq : zip a.2 b = zip c.2 d ↔ a.2=c.2 ∧ b=d := by
    simp only [zip,funext_iff,Prod.mk.injEq,forall_and]
  simp only [pack,wire,eq,direct,Prod.ext_iff,and_assoc]

theorem swap_wire (F : Type) : site (permK (Equiv.prodComm F F)) = reverseWire F := by
  funext a b c d
  simp [site,permK,reverseWire]

theorem pack_sum {I : Type} (S : Finset I) (T : I → MatrixAt Q (Data F m)) :
    pack (∑ i ∈ S, T i) = ∑ i ∈ S, pack (T i) := by
  funext a b c d
  simp [pack,sum_apply]

end
end Planar
#print axioms Planar.packed_wire

