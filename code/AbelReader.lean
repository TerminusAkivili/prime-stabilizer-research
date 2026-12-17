import AbelSize
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

variable {n p b : ℕ}

def quotientN (X : Type) [AddCommGroup X] (n p : ℕ) :=
  (QuotientAddGroup.mk' (multiples (p*n) X)).comp (nsmulAddMonoidHom (α:=X) n)

abbrev baseMap (X : Type) [AddCommGroup X] (n p : ℕ) :=
  (quotientN X n p).rangeRestrict

theorem base_read (h : Fintype.card (multiples (p*n) X) ≤ b) :
    Reading (baseMap X n p) n p b := by
  refine ⟨AddMonoidHom.rangeRestrict_surjective _,?_,multiples (p*n) X,h,?_⟩
  · rintro ⟨_,x,rfl⟩
    apply Subtype.ext
    change p • (QuotientAddGroup.mk' (multiples (p*n) X)) (n • x)=0
    rw [← map_nsmul,← mul_smul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,rfl⟩
  intro x t
  exact (QuotientAddGroup.eq_zero_iff _).mp (congrArg Subtype.val t)

def blocks (I : Type) (s : X →+ Y) : (I → X) →+ (I → Y) where
  toFun x i := s (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' x y := funext fun i => map_add s (x i) (y i)

omit [Fintype Y] in
theorem Reading.blocks {s : X →+ Y} (h : Reading s n p b) (I : Type) [Fintype I] [DecidableEq I] :
    Reading (blocks I s) n p (b^Fintype.card I) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    choose x hx using fun t => h.onto (i t)
    exact ⟨x,funext hx⟩
  · intro i;exact funext fun t => h.torsion (i t)
  obtain ⟨K,hk,t⟩ := h.bound
  let L : AddSubgroup (I → X) := {
    carrier := {x | ∀ i, x i ∈ K}
    zero_mem' := fun _ => K.zero_mem
    add_mem' := fun {x y} hx hy i => K.add_mem (hx i) (hy i)
    neg_mem' := fun {x} hx i => K.neg_mem (hx i) }
  refine ⟨L,?_,fun x e i => t (x i) (congrFun e i)⟩
  have inj : Fintype.card L ≤ Fintype.card (I → K) :=
    Fintype.card_le_of_injective (fun x i => (⟨x.val i,x.property i⟩:K))
      (fun _ _ e => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i)))
  rw [Fintype.card_fun] at inj
  exact inj.trans (Nat.pow_le_pow_left hk _)

section
variable {I : Type} [Fintype I] [DecidableEq I]
omit [Fintype Y] in
theorem prob_power (s : X →+ Y) (f : X → ℂ) (y : I → Y) :
    prob (blocks I s) (Fidelity.power I f) y = ∏ i, prob s f (y i) := by
  rw [prob_sum]
  simp_rw [prob_sum]
  rw [Fintype.prod_sum (κ:=fun _ : I => X)
    (fun i x => if s x=y i then ‖f x‖^2 else 0)]
  apply sum_congr rfl
  intro x _
  simp only [Fidelity.power,norm_prod,← prod_pow,Fintype.prod_ite_zero]
  have k : blocks I s x = y ↔ ∀ i, s (x i)=y i := funext_iff
  simp only [k]

end

end
end AbelPauli
#print axioms AbelPauli.base_read
#print axioms AbelPauli.Reading.blocks
#print axioms AbelPauli.prob_power
