import AbelFourier
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

def graph (B : X →+ Dual X) : X →+ Label X := (AddMonoidHom.id X).prod B

theorem chirp {B : X →+ Dual X} (s : ∀ x y, B x y=B y x) :
    ∃ d : X → ℂ, (∀ x, ‖d x‖=1) ∧ ∀ x, (x,B x) ∈ modes d := by
  have t : (graph B).range ≤ perp (graph B).range := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact (skew_one _ _).mpr (s x y)
  obtain ⟨f,hn,k⟩ := joint_vector t
  have r : Ray f := by
    apply ray_of_size hn
    exact Fintype.card_le_of_injective (fun x => ⟨graph B x,k ⟨x,rfl⟩⟩)
      (fun _ _ e => congrArg (fun a : modes f => a.val.1) e)
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  change f x≠0 at hx
  refine ⟨(f x)⁻¹ • f,fun y => ?_,fun y => ?_⟩
  · have ne : f y≠0 := move_ne ⟨graph B (y-x),k ⟨_,rfl⟩,rfl⟩ hx
    rw [Pi.smul_apply,norm_smul,norm_inv,← r.flat_abs hx ne,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  obtain ⟨a,ha,e⟩ := k (show (y,B y) ∈ (graph B).range from ⟨y,rfl⟩)
  exact ⟨a,ha,by rw [shift_scale,e,smul_comm]⟩

def shear (B : X →+ Dual X) : Label X ≃+ Label X where
  toFun v := (v.1,v.2+B v.1)
  invFun v := (v.1,v.2-B v.1)
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' v w := Prod.ext rfl (by simp [add_add_add_comm])

def diag (d : X → ℂ) : Module.End ℂ (X → ℂ) where
  toFun f x := d x*f x
  map_add' f g := by funext x; simp [mul_add]
  map_smul' c f := by funext x; simp [mul_left_comm]

omit [AddCommGroup X] in
theorem diag_gram {d : X → ℂ} (hd : ∀ x, ‖d x‖=1) (f g : X → ℂ) :
    bracket (diag d f) (diag d g) = bracket f g := by
  apply sum_congr rfl
  intro x _
  change conj (d x*f x)*(d x*g x) = _
  rw [map_mul,mul_mul_mul_comm,Complex.conj_mul',hd]
  simp

theorem Clifford.bend {B : X →+ Dual X} (s : ∀ x y, B x y=B y x) :
    ∃ T : Clifford X X, T.lab=shear B := by
  obtain ⟨d,hd,e⟩ := chirp s
  refine ⟨⟨unitaryEquiv (diag d) (diag_gram hd) rfl,shear B,diag_gram hd,?_⟩,rfl⟩
  intro v
  obtain ⟨a,ha,t⟩ := e v.1
  refine ⟨a,ha,fun f => ?_⟩
  funext x
  change (v.2+B v.1) x * (d (x+v.1)*f (x+v.1)) = a*(d x*(v.2 x*f (x+v.1)))
  have k : B v.1 x * d (x+v.1) = a*d x := congrFun t x
  rw [AddChar.add_apply]
  linear_combination v.2 x*f (x+v.1)*k

end
end AbelPauli
#print axioms AbelPauli.Clifford.bend
