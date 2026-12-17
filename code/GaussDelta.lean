import GaussForm
open Finset AffinePhase
namespace Gauss
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]

theorem vanishes [Fintype V] (f : V → ℂ) (v : V) (a : ℂ)
    (ha : a ≠ 1) (e : ∀ x, f (x+v) = a * f x) : ∑ x, f x = 0 := by
  have t : (1:ℂ) * ∑ x, f x = a * ∑ x, f x := by
    rw [one_mul,mul_sum]
    exact Fintype.sum_equiv (Equiv.addRight v).symm _ _ (fun x => by
      simpa using e ((Equiv.addRight v).symm x))
  by_contra h
  exact ha (mul_right_cancel₀ h t.symm)

theorem dualDelta [Module F V] [Fintype (V →ₗ[F] F)] [DecidableEq V] (x : V) :
    (∑ l : V →ₗ[F] F, χ (l x)) =
      if x = 0 then (Fintype.card (V →ₗ[F] F) : ℂ) else 0 := by
  by_cases hx : x=0
  · simp [hx]
  rw [if_neg hx]
  obtain ⟨l,hl,_⟩ := Submodule.exists_le_ker_of_notMem
    (show x ∉ (⊥ : Submodule F V) from hx)
  apply vanishes _ l (χ (l x))
  · intro h
    exact hl (ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one χ).symm))
  · intro m
    simp [AddChar.map_add_eq_mul,mul_comm]

abbrev dualFinite (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] : Fintype (V →ₗ[ZMod p] ZMod p) := by
  classical
  haveI : Finite (V →ₗ[ZMod p] ZMod p) :=
    Finite.of_injective (fun l => (l : V → ZMod p)) DFunLike.coe_injective
  exact Fintype.ofFinite _

namespace Form
variable [Finite V]

theorem atZero (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] [DecidableEq V] :
    Form p (fun x : V => if x=0 then 1 else 0) := by
  letI := dualFinite p V
  refine ⟨V →ₗ[ZMod p] ZMod p,inferInstance,inferInstance,inferInstance,
    fun z => z.2 z.1,(Fintype.card (V →ₗ[ZMod p] ZMod p) : ℂ)⁻¹,?_,?_⟩
  · intro x d
    simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,
      Prod.snd_neg,Prod.fst_zero,Prod.snd_zero,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.neg_apply,map_add,map_sub,map_neg,map_zero]
    ring
  · intro x
    dsimp only
    rw [dualDelta]
    split <;> simp [Fintype.card_ne_zero]

variable [Module (ZMod p) V]

theorem delta [DecidableEq V] {a b : W → V} (ha : Aff a) (hb : Aff b) :
    Form p (fun x => if a x=b x then 1 else 0) := by
  simpa only [sub_eq_zero] using (atZero (V:=V) p).pull
    (a:=fun x => a x-b x) (by intro x y; dsimp only; rw [ha,hb]; abel)

theorem of_stabilizer {f : V → ℂ} (hf : Stabilizer p f) : Form p f := by
  classical
  obtain ⟨o,L,q,_,supp,eq,quad⟩ := hf
  letI := Fintype.ofFinite L
  let a (z : V × L) := z.1
  let b (z : V × L) := o+z.2.val
  have h := ((const (V:=V × L) p (f o)).mul
    ((phase (Qd.of_quad quad)).pull (a:=Prod.snd) (by intro x y; simp))).mul
    (delta (p:=p) (a:=a) (b:=b) (by intro x y; simp [a]) (by
      intro x y; simp [b]; abel))
  convert h.marginal using 1
  funext x
  dsimp only [a,b]
  by_cases hx : x-o ∈ L
  · let v : L := ⟨x-o,hx⟩
    have hv : x = o+v.val := (add_sub_cancel o x).symm
    rw [sum_eq_single v]
    · rw [if_pos hv,mul_one,← eq,← hv]
    · intro j _ hj
      rw [if_neg (fun h => hj (Subtype.ext (add_left_cancel (h.symm.trans hv)))),mul_zero]
    · simp
  · have he : f x=0 := by simpa using not_not.mp (mt (supp _).mp hx)
    rw [he]
    symm
    apply sum_eq_zero
    intro j _
    rw [if_neg (fun h => hx (by rw [h,add_sub_cancel_left]; exact j.property)),mul_zero]

end Form
end
end Gauss
#print axioms Gauss.Form.of_stabilizer
