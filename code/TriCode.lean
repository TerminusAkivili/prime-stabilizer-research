import TriBase
open Finset Real Gauss
open scoped Classical
namespace Planar.Codes
noncomputable section
variable {p : ℕ} [Fact p.Prime] {V A B C : Type} {u : Corner}
  [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup A] [Module (ZMod p) A]
  [AddCommGroup B] [Module (ZMod p) B] [AddCommGroup C] [Module (ZMod p) C]
  [Fintype A] [Fintype B] [Fintype C] [Fintype V]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)

def onGraph (d : A × B →ₗ[F] C) : Tri A B C :=
  fun x => unitEntry (d (x.1,x.2.1)) x.2.2

theorem graph_cost (P : ThreeChart u) (d : A × B →ₗ[F] C) :
    P.val (onGraph d) ≤ exp (dim C) := by
  letI := dualFinite p C
  let N : ℂ := Fintype.card (C →ₗ[F] F)
  let f (l : C →ₗ[F] F) (x : A) := N⁻¹ * χ (l (d (x,0)))
  let g (l : C →ₗ[F] F) (y : B) := χ (l (d (0,y)))
  let h (l : C →ₗ[F] F) (z : C) := χ (-l z)
  have e : onGraph d = spread f g h := by
    funext x
    rcases x with ⟨x,y,z⟩
    have step (l : C →ₗ[F] F) : f l x*g l y*h l z=N⁻¹*χ (l (d (x,y)-z)) := by
      unfold f g h
      rw [show (x,y)=(x,0)+(0,y) by simp,map_sub l,map_add d,map_add l]
      simp only [sub_eq_add_neg,AddChar.map_add_eq_mul]
      ring
    simp only [onGraph,spread,step,← mul_sum,dualDelta,sub_eq_zero,unitEntry]
    split
    · exact (inv_mul_cancel₀ (by unfold N; exact_mod_cast (Fintype.card_pos (α:= C →ₗ[F] F)).ne' : N ≠ 0)).symm
    · simp
  have hd : dim (C →ₗ[F] F) = dim C := by
    letI := Module.Finite.of_finite (R:=F) (M:=C)
    let t := (Module.finBasis F C).toDualEquiv
    rw [dim,dim, Fintype.card_congr t.symm.toEquiv]
  rw [e]
  simpa only [fee,if_true,Corner.equal,hd] using
    P.diagonal f g h True True True (by simp) (by simp) (by simp)

theorem Stuck.base (P : ThreeChart u) {a : V →ₗ[F] A} {b : V →ₗ[F] B}
    {c : V →ₗ[F] C} (hs : Stuck a b c) :
    P.val (emit a b c) ≤ exp (u.charge (foot a) (foot b) (foot c)) := by
  letI := Fintype.ofFinite (LinearMap.range a)
  letI := Fintype.ofFinite (LinearMap.range b)
  letI := Fintype.ofFinite (LinearMap.range c)
  let d := c.rangeRestrict.comp hs.iso.symm.toLinearMap
  have eq : emit a.rangeRestrict b.rangeRestrict c.rangeRestrict = onGraph d := by
    funext x
    let i := hs.iso.symm (x.1,x.2.1)
    have hi : hs.iso i = (x.1,x.2.1) := hs.iso.apply_symm_apply _
    have ha : a.rangeRestrict i=x.1 := congrArg Prod.fst hi
    have hb : b.rangeRestrict i=x.2.1 := congrArg Prod.snd hi
    rw [emit,spread,sum_eq_single i]
    · rw [ha,hb,show unitEntry x.1 x.1 = 1 by simp [unitEntry],
        show unitEntry x.2.1 x.2.1 = 1 by simp [unitEntry],one_mul,one_mul]
      rfl
    · intro j _ hj
      by_cases h : a.rangeRestrict j=x.1
      · have g : b.rangeRestrict j≠x.2.1 := fun h' =>
          hj (hs.iso.injective ((Prod.ext h h').trans hi.symm))
        simp [unitEntry,g]
      · simp [unitEntry,h]
    · simp
  have hp : P.val (emit a b c) ≤
      P.val (emit a.rangeRestrict b.rangeRestrict c.rangeRestrict) :=
    P.transform a.rangeRestrict b.rangeRestrict c.rangeRestrict
      (fun z => unitEntry z.val) (fun z => unitEntry z.val) (fun z => unitEntry z.val)
  rw [eq] at hp
  rw [hs.equal_foot.1,hs.equal_foot.2,Corner.equal,foot,size_eq]
  exact hp.trans (graph_cost P d)

set_option maxHeartbeats 900000 in
theorem projected (P : ThreeChart u) {W : Type} [AddCommGroup W] [Module F W] [Fintype W]
    (a : W →ₗ[F] A) (b : W →ₗ[F] B) (c : W →ₗ[F] C) :
    P.val (emit a b c) ≤ exp (u.charge (foot a) (foot b) (foot c)) := by
  by_cases hs : Stuck a b c
  · exact hs.base P
  unfold Stuck at hs
  push Not at hs
  obtain ⟨v,hv⟩ := hs
  obtain ⟨l,hl,hk⟩ := Submodule.exists_le_ker_of_notMem hv
  exact peeled P a b c v l hl hk (projected P (a.domRestrict (LinearMap.ker l))
    (b.domRestrict (LinearMap.ker l)) (c.domRestrict (LinearMap.ker l)))
termination_by Fintype.card W
decreasing_by
  refine Fintype.card_lt_of_injective_not_surjective (fun x : LinearMap.ker l => x.val)
    Subtype.val_injective ?_
  intro h
  obtain ⟨y,hy⟩ := h v
  exact hl (by rw [← hy]; exact y.property)

theorem upper (P : ThreeChart u) (a : V →ₗ[F] A) (b : V →ₗ[F] B) (c : V →ₗ[F] C) :
    P.val (emit a b c) ≤ exp (u.charge (dim A) (dim B) (dim C)) := by
  apply (projected P a b c).trans
  rw [← size_eq,← size_eq,← size_eq]
  exact exp_le_exp.mpr (u.inc (size_mono (fun x : LinearMap.range a => x.val) Subtype.val_injective)
    (size_mono (fun x : LinearMap.range b => x.val) Subtype.val_injective)
    (size_mono (fun x : LinearMap.range c => x.val) Subtype.val_injective))
end
end Planar.Codes
#print axioms Planar.Codes.upper
