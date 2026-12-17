import FidelityLimit
import ExtractionInstrument

/- A syntactic branch has one Gaussian kernel on all its inputs.
The kernel need not be normalized. In particular it acts on
entangled summands, even though the branch is specified on powers. -/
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

open Postselect
variable {m n : ℕ}

omit [Fintype X] in
theorem interpolates [Module (ZMod p) X] (odd : (2:F)≠0)
    {v : X → F} (h : Postselect.Form v) : Gauss.Aff v := by
  intro x y
  let t : F := 2⁻¹
  have e : 1-t=t := by unfold t; field_simp; ring
  have u := h x y t
  have w := h (x+y) 0 t
  rw [e,← smul_add] at u
  rw [e,smul_zero,add_zero,u] at w
  apply mul_left_cancel₀ (show t ≠ 0 from inv_ne_zero odd)
  linear_combination -w

def Realizes (p : ℕ) [Fact p.Prime] {X Y : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] (n : ℕ) (u : (X → ℂ) → Y → ℂ) :=
  ∃ M : Kernel (Fin n → X) Y, Gauss.Form p M ∧ ∀ f, act M (copies n f) = u f

omit [Fintype Y] in
theorem Realizes.mul {u v : (X → ℂ) → Y → ℂ} (hu : Realizes p m u)
    (hv : Realizes p n v) : Realizes p (m+n) (fun f y => u f y * v f y) := by
  obtain ⟨M,hM,eM⟩ := hu
  obtain ⟨N,hN,eN⟩ := hv
  let left (z : (Fin (m+n) → X) × Y) := ((fun i : Fin m => z.1 (Fin.castAdd n i)),z.2)
  let right (z : (Fin (m+n) → X) × Y) := ((fun i : Fin n => z.1 (Fin.natAdd m i)),z.2)
  refine ⟨_,(hM.pull (a:=left) (by intro x y; ext <;> simp [left])).mul
    (hN.pull (a:=right) (by intro x y; ext <;> simp [right])),?_⟩
  intro f
  funext y
  dsimp only
  rw [← eM,← eN]
  unfold act
  rw [← Equiv.sum_comp (Fin.appendEquiv m n),Fintype.sum_prod_type,sum_mul_sum]
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun z _ => ?_))
  simp only [left,right,copies,Fin.prod_univ_add,Fin.appendEquiv_apply,Fin.append_left,
    Fin.append_right]
  ring

omit [Fintype Y] in
theorem Realizes.factor {u : (X → ℂ) → Y → ℂ} (hu : Realizes p n u)
    {v : Y → ℂ} (hv : Gauss.Form p v) :
    Realizes p n (fun f y => v y * u f y) := by
  obtain ⟨M,hM,eM⟩ := hu
  refine ⟨_,(hv.pull (a:=fun z : (Fin n → X) × Y => z.2) (by intro x y; simp)).mul hM,?_⟩
  intro f
  funext y
  dsimp only
  rw [← eM]
  simp [act,Finset.mul_sum,mul_assoc]

omit [Fintype Y] in
theorem Realizes.sum [Module (ZMod p) Z] {u : (X → ℂ) → Y × Z → ℂ}
    (hu : Realizes p n u) : Realizes p n (fun f y => ∑ z, u f (y,z)) := by
  obtain ⟨M,hM,eM⟩ := hu
  refine ⟨_,(hM.pull (a:=fun z : ((Fin n → X) × Y) × Z => (z.1.1,z.1.2,z.2))
    (by intro x y; simp)).marginal,?_⟩
  intro f
  funext y
  dsimp only
  rw [← eM]
  simp only [act,Finset.sum_mul]
  exact sum_comm

omit [Fintype Y] in
theorem Realizes.read [Module (ZMod p) X] {v : Y → X} (hv : Gauss.Aff v) :
    Realizes p 1 (fun f y => f (v y)) := by
  let w (z : (Fin 1 → X) × Y) : Fin 1 → X := fun _ => v z.2
  have hw : Gauss.Aff w := by intro x y; funext i; simp [w,hv _ _]
  refine ⟨_,Gauss.Form.delta (p:=p) (a:=Prod.fst) (by intro x y; simp) hw,?_⟩
  intro f
  funext y
  simp [act,w,copies]

omit [Fintype Y] in
theorem branch [Module (ZMod p) X] [Module (ZMod p) Y] (odd : (2:F) ≠ 0)
    {u : (X → ℂ) → Y → ℂ} (b : Branch p X n u) : Realizes p n u := by
  induction b with
  | read o a b x y hx hy =>
    refine Realizes.read ?_
    intro s t
    dsimp only
    rw [interpolates odd hx,interpolates odd hy,sub_smul,sub_smul,add_smul,add_smul]
    abel
  | phase x y hx hy _ ih =>
    exact ih.factor (Gauss.Form.phase ((interpolates odd hx).times (interpolates odd hy)))
  | check x y hx hy _ ih =>
    simpa only [ite_mul,one_mul,zero_mul] using ih.factor
      (Gauss.Form.delta (p:=p) (interpolates odd hx) (interpolates odd hy))
  | tensor _ _ ih jh => exact ih.mul jh
  | @family A _ _ k s g _ ih =>
    induction s using Finset.induction_on with
    | empty =>
      simp only [card_empty,zero_mul,prod_empty]
      exact ⟨fun _ => 1,Gauss.Form.const p _,by intro f; funext x; simp [act,copies]⟩
    | @insert i s hi js =>
      rw [card_insert_of_notMem hi,Nat.add_mul,one_mul,add_comm]
      simp only [prod_insert hi]
      exact (ih i).mul js
  | contract _ _ ih => exact ih.sum

theorem kernels [Module (ZMod p) X] (odd : (2:F)≠0) (s : Plan p X) :
    Realizes p (count p) (play s) := branch odd (number s)

end
end Fidelity
#print axioms Fidelity.kernels
