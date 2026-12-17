import AbelReduce
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

def unitaryEquiv {I J : Type} [Fintype I] [Fintype J] (L : (I → ℂ) →ₗ[ℂ] (J → ℂ))
    (gram : ∀ f g, bracket (L f) (L g)=bracket f g) (card : Fintype.card I=Fintype.card J) :
    (I → ℂ) ≃ₗ[ℂ] (J → ℂ) := by
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f h
    have k := gram f f
    rw [bracket_self,bracket_self,h] at k
    exact (mass_zero f).mp ((Complex.ofReal_injective k.symm).trans ((mass_zero _).mpr rfl))
  exact LinearEquiv.ofBijective L ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp only [Module.finrank_fintype_fun_eq_card,card])).mp inj⟩

def sums (X : Type) [AddCommGroup X] [Fintype X] : (X → ℂ) →ₗ[ℂ] (Dual X → ℂ) where
  toFun f l := ∑ x, l x*f x
  map_add' f g := by funext l; simp [mul_add,sum_add_distrib]
  map_smul' c f := by funext l; simp [mul_sum,mul_left_comm]

theorem sums_gram (f g : X → ℂ) :
    bracket (sums X f) (sums X g) = Fintype.card X*bracket f g := by
  let t (l : Dual X) (s : X × X) := l (s.2-s.1) * (conj (f s.1)*g s.2)
  calc
    _ = ∑ l, ∑ s, t l s := by
      apply sum_congr rfl
      intro l _
      change conj (∑ x, l x*f x)*(∑ x, l x*g x) = _
      rw [map_sum,sum_mul_sum,Fintype.sum_prod_type]
      refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
      unfold t
      rw [← phase_diff,map_mul]
      ring
    _ = _ := by
      rw [sum_comm]
      simp only [t,← Finset.sum_mul,AddChar.sum_apply_eq_ite,sub_eq_zero,
        Fintype.sum_prod_type]
      simp [bracket,ite_mul,mul_sum]

def ft (X : Type) [AddCommGroup X] [Fintype X] :=
  (((Real.sqrt (Fintype.card X))⁻¹:ℝ):ℂ) • sums X

theorem ft_gram (f g : X → ℂ) : bracket (ft X f) (ft X g) = bracket f g := by
  rw [ft,LinearMap.smul_apply,LinearMap.smul_apply,bracket_scale_left,bracket_scale,
    Complex.conj_ofReal,sums_gram,← mul_assoc,← sq,← Complex.ofReal_pow,inv_pow,
    Real.sq_sqrt (by positivity),Complex.ofReal_inv,Complex.ofReal_natCast,
    inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero (α:=X))]

def rotate (X : Type) [AddCommGroup X] [Fintype X] : Label X ≃+ Label (Dual X) :=
  AddEquiv.prodComm.trans ((AddEquiv.refl _).prodCongr ((AddEquiv.neg X).trans
    AddChar.doubleDualEquiv))

def Clifford.fourier (X : Type) [AddCommGroup X] [Fintype X] : Clifford X (Dual X) where
  map := unitaryEquiv (ft X) ft_gram AddChar.card_eq.symm
  lab := rotate X
  gram := ft_gram
  act v := by
    refine ⟨v.2 v.1,dne _ _,fun f => ?_⟩
    change shift (rotate X v) (ft X f) = v.2 v.1 • ft X (shift v f)
    rw [ft,LinearMap.smul_apply,LinearMap.smul_apply,shift_scale,smul_comm (v.2 v.1)]
    congr 1
    funext l
    change l (-v.1) * (∑ x, (l+v.2) x*f x) = v.2 v.1 * ∑ x, l x*(v.2 x*f (x+v.1))
    rw [mul_sum,mul_sum]
    symm
    apply Fintype.sum_equiv (Equiv.addRight v.1)
    intro x
    simp only [Equiv.coe_addRight,AddChar.add_apply,AddChar.map_add_eq_mul]
    calc
      _ = l (-v.1)*l v.1*(v.2 v.1*(l x*(v.2 x*f (x+v.1)))) := by rw [back,one_mul]
      _ = _ := by ring

end
end AbelPauli
#print axioms AbelPauli.ft_gram
#print axioms AbelPauli.Clifford.fourier
