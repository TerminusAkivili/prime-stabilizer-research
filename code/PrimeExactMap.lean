import PrimeRank
open Finset RankTransfer RegisterPath ComplexConjugate Fidelity
open scoped Classical
namespace Weyl
noncomputable section
attribute [local instance] Gauss.dualFinite
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [Fintype X]
    [AddCommGroup Y] [Module (ZMod p) Y] [Fintype Y] {f g : X → ℂ}

open PauliLine Postselect

theorem one_kernel (odd : (2:F)≠0) (hf : mass f=1) :
    ∃ K : Kernel (Inputs p X) (Triple p), Gauss.Form p K ∧
      ∀ z, act K (copies (count p) f) z = if ¬Ray p f then cubic z else 1 := by
  have hn : f≠0 := by
    intro h
    have e := (mass_zero _).mpr h
    rw [hf] at e; exact one_ne_zero e
  by_cases h : ¬Ray p f
  · have ho : p≠2 := by intro k; subst p; exact odd (by simpa using (CharP.cast_eq_zero (ZMod 2) 2))
    obtain ⟨s,c,hc,e⟩ := (extraction ho).2.2.2 f hn h
    obtain ⟨K,hK,t⟩ := kernels odd s
    refine ⟨_,(Gauss.Form.const p c⁻¹).mul hK,fun z => ?_⟩
    rw [if_pos h]
    change act (c⁻¹ • K) _ _ = _
    have a : act (c⁻¹ • K) (copies (count p) f) z =
        c⁻¹*act K (copies (count p) f) z := by simp [act,mul_assoc,mul_sum]
    rw [a,t,e,inv_mul_cancel_left₀ hc]
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  change f x ≠ 0 at hx
  let a : Inputs p X := fun _ => x
  have ha : copies (count p) f a ≠ 0 := prod_ne_zero_iff.mpr (fun _ _ => hx)
  refine ⟨_,(Gauss.Form.const p (copies (count p) f a)⁻¹).mul
    (Gauss.Form.delta (p:=p) (a:=fun z : Inputs p X × Triple p => z.1)
      (b:=fun _ => a) (by intro x y; simp) (by intro x y; simp)),fun z => ?_⟩
  rw [if_neg h]
  simp [act,mul_ite,ite_mul,ha]

variable {I : Type} [Fintype I] {V : I → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (ZMod p) (V i)] [∀ i, Fintype (V i)]

variable (p) in
def magicCount (u : ∀ i, V i → ℂ) := Fintype.card {i // ¬Ray p (u i)}

theorem product_map (odd : (2:F)≠0) (u : ∀ i, V i → ℂ) (hu : ∀ i, mass (u i)=1) :
    ∃ K : Kernel (Inputs p (∀ i, V i)) (Fin (magicCount p u) → Triple p),
      Gauss.Form p K ∧ act K (copies (count p) (joint u)) = copies (magicCount p u) cubic := by
  choose M hM hm using fun i => one_kernel odd (hu i)
  let b := magicCount p u
  let e : {i // ¬Ray p (u i)} ≃ Fin b := Fintype.equivFin _
  let read (i : I) (w : Fin b → Triple p) : Triple p :=
    if h : ¬Ray p (u i) then w (e ⟨i,h⟩) else 0
  let arg (i : I) (z : Inputs p (∀ i, V i) × (Fin b → Triple p)) :
      Inputs p (V i) × Triple p := ((fun k => z.1 k i),read i z.2)
  have ha (i : I) : Gauss.Aff (arg i) := by
    intro x y
    apply Prod.ext
    · funext j; simp [arg]
    · by_cases h : Ray p (u i) <;> simp [arg,read,h]
  let K := fun z => ∏ i, M i (arg i z)
  refine ⟨K,Gauss.Form.prod univ (f:=fun z i => M i (arg i z))
    (fun i _ => (hM i).pull (ha i)),?_⟩
  funext w
  let flip : (∀ i, Inputs p (V i)) ≃ Inputs p (∀ i, V i) :=
    ⟨fun v k i => v i k,fun v i k => v k i,fun _ => rfl,fun _ => rfl⟩
  calc
    _ = ∏ i, act (M i) (copies (count p) (u i)) (read i w) := by
      unfold act
      rw [← Equiv.sum_comp flip,Fintype.prod_sum]
      apply sum_congr rfl
      intro z _
      simp only [K,arg,flip,Equiv.coe_fn_mk,copies,joint,Finset.prod_mul_distrib]
      rw [Finset.prod_comm (s:=univ) (t:=univ) (f:=fun k i => u i (z i k))]
    _ = ∏ i, if h : ¬Ray p (u i) then cubic (w (e ⟨i,h⟩)) else 1 := by
      apply prod_congr rfl
      intro i _
      rw [hm]
      by_cases h : Ray p (u i) <;> simp [h,read]
    _ = _ := by
      rw [Fintype.prod_dite,prod_const_one,mul_one]
      exact Equiv.prod_comp e (fun i => cubic (w i))

omit [Fintype Y] [Module (ZMod p) Y] in
theorem apply_map {K : Kernel X Y} {L : Type} [Fintype L] (hk : Gauss.Form p K)
    (h : Decomposes (dict p X) L f) : Decomposes (dict p Y) L (act K f) := by
  obtain ⟨s,hs,rfl⟩ := h
  refine ⟨fun i => act K (s i),fun i => act_gauss hk (hs i),?_⟩
  funext y
  simp only [act,sum_apply,mul_sum]
  exact sum_comm

end
end Weyl
#print axioms Weyl.product_map
