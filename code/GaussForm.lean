import CubicBound
import PauliLine

/- An unnormalized path sum over an arbitrary finite prime-field vector
space. Hidden coordinates can be added or eliminated without fixing a
basis. The last scalar may be zero. -/
open Finset ComplexConjugate
namespace Gauss
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]

def Aff (f : V → W) := ∀ x y, f (x+y) = f x + f y - f 0

theorem Aff.sub {f : V → W} (h : Aff f) (x y : V) :
    f (x-y) = f x - f y + f 0 := by
  have e := h (x-y) y
  rw [sub_add_cancel] at e
  rw [e]
  abel

theorem Aff.comp {H : Type} [AddCommGroup H] {f : V → W} {g : H → V}
    (hf : Aff f) (hg : Aff g) : Aff (fun x => f (g x)) := by
  intro x y
  dsimp only
  rw [hg,hf.sub,hf]
  abel

def Qd (q : V → F) := ∀ x d, q (x+d)+q (x-d)-2*q x=q d+q (-d)-2*q 0

theorem Qd.pull {q : V → F} (hq : Qd q) {f : W → V} (hf : Aff f) :
    Qd (fun x => q (f x)) := by
  intro x d
  have e (y : W) :
      q (f (y+d)) + q (f (y-d)) - 2*q (f y) =
      q (f d-f 0)+q (-(f d-f 0))-2*q 0 := by
    rw [hf,hf.sub,show f y+f d-f 0=f y+(f d-f 0) by abel,
      show f y-f d+f 0=f y-(f d-f 0) by abel]
    exact hq _ _
  rw [e]
  simpa using (e 0).symm

theorem Qd.add {q r : V → F} (hq : Qd q) (hr : Qd r) :
    Qd (fun x => q x + r x) := by
  intro x d
  linear_combination hq x d + hr x d

theorem Qd.neg {q : V → F} (hq : Qd q) : Qd (fun x => -q x) := by
  intro x d
  linear_combination -hq x d

theorem Aff.quadratic {f : V → F} (hf : Aff f) : Qd f := by
  intro x d
  have h : f (-d) = f 0-f d+f 0 := by simpa using hf.sub 0 d
  rw [hf,hf.sub,h]
  ring

theorem Aff.times {f g : V → F} (hf : Aff f) (hg : Aff g) : Qd (fun x => f x*g x) := by
  intro x d
  have h : f (-d) = f 0-f d+f 0 := by simpa using hf.sub 0 d
  have e : g (-d) = g 0-g d+g 0 := by simpa using hg.sub 0 d
  dsimp only
  rw [hf,hf.sub,h,hg,hg.sub,e]
  ring

theorem Qd.of_quad [Module F V] {q : V → F} (hq : AffinePhase.Quadratic q) : Qd q := by
  obtain ⟨B,l,e⟩ := hq
  intro x d
  rw [e (x+d),e (x-d),e x,e d,e (-d)]
  simp only [map_add,map_sub,map_neg,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.neg_apply]
  ring

def Form (p : ℕ) [Fact p.Prime] {V : Type} [AddCommGroup V] (f : V → ℂ) : Prop :=
  ∃ (H : Type) (_ : AddCommGroup H) (_ : Module (ZMod p) H) (_ : Fintype H)
    (q : V × H → ZMod p) (c : ℂ), Qd q ∧ ∀ x, f x = c * ∑ h, ZMod.stdAddChar (q (x,h))

namespace Form
variable {f g : V → ℂ}

theorem const (p : ℕ) [Fact p.Prime] (c : ℂ) : Form p (fun _ : V => c) := by
  refine ⟨Fin 0 → ZMod p,inferInstance,inferInstance,inferInstance,fun _ => 0,c,
    by intros _ _; simp,fun _ => ?_⟩
  simp

theorem phase {q : V → F} (h : Qd q) : Form p (fun x => χ (q x)) := by
  refine ⟨Fin 0 → F,inferInstance,inferInstance,inferInstance,fun x => q x.1,1,
    fun x d => h x.1 d.1,fun _ => ?_⟩
  simp

theorem pull (h : Form p f) {a : W → V} (ha : Aff a) : Form p (fun x => f (a x)) := by
  obtain ⟨H,ad,md,fin,q,c,hq,eq⟩ := h
  refine ⟨H,ad,md,fin,fun z => q (a z.1,z.2),c,?_,fun x => eq (a x)⟩
  exact hq.pull (f:=fun z : W × H => (a z.1,z.2)) (by
    intro x y
    apply Prod.ext <;> simp [ha _ _])

theorem mul (hf : Form p f) (hg : Form p g) : Form p (fun x => f x*g x) := by
  obtain ⟨H,ad,md,fin,q,c,hq,eq⟩ := hf
  obtain ⟨J,aj,mj,fj,r,d,hr,er⟩ := hg
  let a (z : V × H × J) := (z.1,z.2.1)
  let b (z : V × H × J) := (z.1,z.2.2)
  refine ⟨H × J,inferInstance,inferInstance,inferInstance,fun z => q (a z)+r (b z),c*d,
    (hq.pull (f:=a) (by intro x y; simp [a])).add
      (hr.pull (f:=b) (by intro x y; simp [b])),fun x => ?_⟩
  dsimp only
  rw [eq,er,mul_mul_mul_comm,sum_mul_sum,Fintype.sum_prod_type]
  simp only [a,b,AddChar.map_add_eq_mul]

theorem starred (hf : Form p f) : Form p (fun x => star (f x)) := by
  obtain ⟨H,ad,md,fin,q,c,hq,eq⟩ := hf
  refine ⟨H,ad,md,fin,fun z => -q z,star c,hq.neg,fun x => ?_⟩
  simp [eq,AddChar.map_neg_eq_conj]

theorem prod {I : Type} (s : Finset I) {f : V → I → ℂ} (h : ∀ i ∈ s, Form p (fun x => f x i)) :
    Form p (fun x => ∏ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (V:=V) p 1)
  | @insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem marginal [Module F W] [Fintype W] {f : V × W → ℂ} (h : Form p f) :
    Form p (fun x => ∑ w, f (x,w)) := by
  obtain ⟨H,ad,md,fin,q,c,hq,eq⟩ := h
  let a (z : V × W × H) := ((z.1,z.2.1),z.2.2)
  refine ⟨W × H,inferInstance,inferInstance,inferInstance,fun z => q (a z),c,
    hq.pull (f:=a) (by intro x y; simp [a]),fun x => ?_⟩
  simp only [eq,← mul_sum,Fintype.sum_prod_type,a]
end Form
end
end Gauss
#print axioms Gauss.Form.marginal

