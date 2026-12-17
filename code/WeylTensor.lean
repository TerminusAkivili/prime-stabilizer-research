import WeylCompare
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


def prodLabel (p : ℕ) [Fact p.Prime] (X Y : Type)
    [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y] [Module (ZMod p) Y] :
    Label p X × Label p Y ≃ Label p (X × Y) where
  toFun z := ((z.1.1,z.2.1),z.1.2.coprod z.2.2)
  invFun z := ((z.1.1,z.2.comp (LinearMap.inl (ZMod p) X Y)),
               (z.1.2,z.2.comp (LinearMap.inr (ZMod p) X Y)))
  left_inv z := by ext <;> simp
  right_inv z := by
    apply Prod.ext; · rfl
    apply LinearMap.ext; intro x
    simp only [LinearMap.coprod_apply,LinearMap.comp_apply,LinearMap.inl_apply,
      LinearMap.inr_apply,← map_add]
    simp

variable (p) in
theorem alpha_prod (f : X → ℂ) (g : Y → ℂ) :
    alpha p (outer f g) = alpha p f * alpha p g := by
  have e (u : Label p X) (v : Label p Y) :
      shift (prodLabel p X Y (u,v)) (outer f g) = outer (shift u f) (shift v g) := by
    funext z
    simp [outer,shift,prodLabel,AddChar.map_add_eq_mul]
    ring
  unfold alpha
  rw [← Equiv.sum_comp (prodLabel p X Y),Fintype.sum_prod_type,Fintype.card_prod,
    Nat.cast_mul,div_mul_div_comm,sum_mul_sum]
  congr 1
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  simp only [energy,coeff,e,paired,norm_mul,mul_pow]

theorem alpha_change (e : X ≃ₗ[F] Y) (f : Y → ℂ) :
    alpha p (f ∘ e) = alpha p f := by
  let j : Dual p X ≃ₗ[F] Dual p Y := e.arrowCongr (LinearEquiv.refl F F)
  let k : Label p X ≃ Label p Y := e.toEquiv.prodCongr j.toEquiv
  have t (u : Label p X) : coeff (f ∘ e) u = coeff f (k u) := by
    apply Fintype.sum_equiv e.toEquiv
    intro x
    have ee : (j u.2) (e x)=u.2 x := by simp [j]
    change conj (f (e x))*(χ (u.2 x)*f (e (x+u.1))) =
      conj (f (e x))*(χ ((j u.2) (e x))*f (e x+e u.1))
    rw [ee,map_add]
  simp only [alpha,energy,t,Fintype.card_congr e.toEquiv]
  rw [Equiv.sum_comp k (fun u => (‖coeff f u‖^2)^2)]

abbrev Register (p n : ℕ) := Fin n → ZMod p

def headEquiv (p n : ℕ) [Fact p.Prime] :
    Register p (n+1) ≃ₗ[ZMod p] ZMod p × Register p n where
  toEquiv := (Fin.consEquiv (fun _ : Fin (n+1) => ZMod p)).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype X] [Fintype Y] in
theorem _root_.Fidelity.aff_linear (e : X ≃ₗ[F] Y) : Gauss.Aff e := by
  intro x y; simp

def unpack (n : ℕ) (X : Type) [AddCommGroup X] [Module (ZMod p) X] :
    (Fin (n+1) → X) ≃ₗ[F] X × (Fin n → X) where
  toEquiv := (Fin.consEquiv (fun _ : Fin (n+1) => X)).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (p) in
theorem alpha_copies (f : X → ℂ) (n : ℕ) (hn : 0 < n) :
    alpha p (copies n f)=alpha p f ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · subst n
      let e : (Fin 1 → X) ≃ₗ[F] X := LinearEquiv.funUnique _ _ _
      have ht : copies 1 f = f ∘ e := by funext y; simp [copies,e]
      rw [ht,alpha_change,pow_one]
    have ht : copies (n+1) f = (outer f (copies n f)) ∘ (unpack (p:=p) n X) := by
      funext y
      rw [copies,Fin.prod_univ_succ]; rfl
    rw [ht,alpha_change,alpha_prod,ih (Nat.pos_of_ne_zero h),pow_succ']

end
end Weyl
#print axioms Weyl.alpha_prod
#print axioms Weyl.alpha_copies
