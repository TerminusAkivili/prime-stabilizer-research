import FidelityExtract

/- Composing instruments, uniform choice, and a change of register.
These identities retain the full record rather than coarse-graining
output branches. -/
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

variable {J I : Type} [Fintype J] [Fintype I]
  {K : J → Kernel X Y} {M : I → Kernel Y Z}

theorem gate_of_complete (hg : ∀ j, Gauss.Form p (K j))
    (h : ∀ f g, (∑ j, bracket (act (K j) f) (act (K j) g)) = bracket f g) :
    Gate p K := by
  let d (x : X) (y : X) := if x=y then (1:ℂ) else 0
  have e (x : X) (j : J) : act (K j) (d x) = fun y => K j (x,y) := by
    funext z; simp [act,d]
  refine ⟨hg,?_⟩
  intro x y
  have t := h (d x) (d y)
  have l : bracket (d x) (d y) = if x=y then 1 else 0 := by
    simp [d,bracket]
  rw [l] at t
  simpa only [e,bracket] using t

def cascade (K : J → Kernel X Y) (M : I → Kernel Y Z) (j : J × I) : Kernel X Z :=
  fun z => ∑ y, M j.2 (y,z.2)*K j.1 (z.1,y)

omit [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Fintype Z]
    [Fintype J] [Fintype I] in
theorem act_cascade (K : J → Kernel X Y) (M : I → Kernel Y Z)
    (j : J × I) (f : X → ℂ) :
    act (cascade K M j) f = act (M j.2) (act (K j.1) f) := by
  funext z
  simp only [cascade,act,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact sum_comm

theorem Gate.cascade [Module (ZMod p) Y] (h : Gate p K) (t : Gate p M) :
    Gate p (Fidelity.cascade K M) := by
  apply gate_of_complete
  · intro j
    exact Gauss.Form.marginal (((t.gauss j.2).pull
      (a:=fun z : (X × Z) × Y => (z.2,z.1.2)) (by intro x y; simp)).mul
      ((h.gauss j.1).pull (a:=fun z : (X × Z) × Y => (z.1.1,z.2))
        (by intro x y; simp)))
  intro f g
  rw [Fintype.sum_prod_type]
  simp only [act_cascade,t.complete,h.complete]

def choice (K : I → J → Kernel X Y) (j : I × J) := normal I • K j.1 j.2

omit [AddCommGroup X] [AddCommGroup Y] [Fintype Y] [Fintype J] in
theorem act_choice (K : I → J → Kernel X Y) (j : I × J) (f : X → ℂ) :
    act (choice K j) f = normal I • act (K j.1 j.2) f := by
  funext y; simp [choice,act,mul_sum,mul_assoc]

theorem normal_gram (I : Type) [Fintype I] [Nonempty I] :
    conj (normal I)*normal I*Fintype.card I=1 := by
  rw [Complex.conj_mul']
  exact_mod_cast normal_sq I

omit [Fintype X] in
theorem random [Nonempty I] {K : I → J → Kernel X Y}
    (h : ∀ i, Gate p (K i)) : Gate p (choice K) := by
  refine ⟨fun j => (Gauss.Form.const p (normal I)).mul ((h j.1).gauss j.2),?_⟩
  intro x x'
  have e (j : I × J) (y : Y) :
      conj (choice K j (x,y))*choice K j (x',y) = conj (normal I)*normal I*
      (conj (K j.1 j.2 (x,y))*K j.1 j.2 (x',y)) := by
    simp only [choice,Pi.smul_apply,smul_eq_mul,map_mul]
    ring
  rw [Fintype.sum_prod_type]
  simp only [e,← Finset.mul_sum,fun i => (h i).gram x x',sum_const,card_univ,
    nsmul_eq_mul]
  rw [← mul_assoc,normal_gram,one_mul]

def recode (e : X ≃ Y) (_j : Unit) (z : X × Y) := if e z.1=z.2 then (1:ℂ) else 0

omit [AddCommGroup X] [AddCommGroup Y] [Fintype Y] in
theorem act_recode (e : X ≃ Y) (j : Unit) (f : X → ℂ) :
    act (recode e j) f = f ∘ e.symm := by
  funext y
  unfold act
  rw [sum_eq_single (e.symm y)]
  · simp [recode]
  · intro x _ hx
    have ne : e x ≠ y := by intro h; apply hx; exact e.injective (by rw [h,e.apply_symm_apply])
    simp [recode,ne]
  · simp

theorem change_gate [Module (ZMod p) Y] {e : X ≃ Y} (h : Gauss.Aff e) : Gate p (recode e) := by
  apply gate_of_complete
  · intro j
    exact Gauss.Form.delta (p:=p) (a:=fun z : X × Y => e z.1) (b:=Prod.snd)
      (by intro x y; simp [h _ _]) (by intro x y; simp)
  intro f g
  simp only [act_recode,Fintype.sum_unique]
  exact Equiv.sum_comp e.symm (fun x => conj (f x)*g x)

end
end Fidelity
#print axioms Fidelity.Gate.cascade
#print axioms Fidelity.random
