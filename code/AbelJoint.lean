import AbelOne
import FidelityRepeat
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Fidelity (joint power mass_power)

variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] [Fintype J] in
def byIndex (e : I ≃ J) (V : J → Type) [∀ j, AddCommGroup (V j)] :
    (∀ j, V j) ≃+ (∀ i, V (e i)) :=
  { (Equiv.piCongrLeft V e).symm with map_add' := fun _ _ => rfl }

omit [Fintype I] in
def byOption (V : Option I → Type) [∀ i, AddCommGroup (V i)] :
    (∀ i, V i) ≃+ V none × (∀ i, V (some i)) :=
  { Equiv.piOptionEquivProd with map_add' := fun _ _ => rfl }

omit [Fintype I] [Fintype X] in
def reshuffle (e : I ≃ J) (X : Type) [AddCommGroup X] : (J → X) ≃+ (I → X) :=
  byIndex e (fun _ => X)

theorem ray_joint (I : Type) [Fintype I] (V : I → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Fintype (V i)]
    (u : ∀ i, V i → ℂ) (h : ∀ i, Ray (u i)) : Ray (joint u) := by
  revert V
  refine Fintype.induction_empty_option (P:=fun I (_ : Fintype I) => ∀ (V : I → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Fintype (V i)] (u : ∀ i, V i → ℂ),
    (∀ i, Ray (u i)) → Ray (joint u)) ?_ ?_ ?_ I
  · intro I J _ e ih V _ _ u h
    letI := Fintype.ofEquiv J e.symm
    have ht := ih (fun i => V (e i)) (fun i => u (e i)) (fun i => h (e i))
    have t := ht.rename (byIndex e V)
    have k : joint u = fun x => joint (fun i => u (e i)) (byIndex e V x) := by
      funext x
      exact (Equiv.prod_comp e (fun j => u j (x j))).symm
    rw [k];exact t
  · intro V _ _ u h
    simpa [joint] using ray_char (0:Dual (∀ i, V i))
  · intro I _ ih V _ _ u h
    have t := ih (fun i => V (some i)) (fun i => u (some i)) (fun i => h (some i))
    have e := ((h none).tensor t).rename (byOption V)
    have k : joint u = fun x => pair (u none) (joint (fun i => u (some i))) (byOption V x) := by
      funext x
      rw [joint,Fintype.prod_option];rfl
    rw [k];exact e

theorem Ray.power (h : Ray f) (I : Type) [Fintype I] : Ray (power I f) :=
  ray_joint I _ (fun _ => f) (fun _ => h)

theorem mass_joint (I : Type) [Fintype I] {V : I → Type} [∀ i, Fintype (V i)]
    (u : ∀ i, V i → ℂ) : mass (joint u) = ∏ i, mass (u i) := by
  simp only [mass,joint,norm_prod,← Finset.prod_pow]
  exact (Fintype.prod_sum (κ:=V) (fun i x => ‖u i x‖^2)).symm

theorem alpha_pair (f : X → ℂ) (g : Y → ℂ) :
    alpha (pair f g)=alpha f * alpha g := by
  let e : Label X × Label Y ≃ Label (X × Y) := Equiv.ofBijective
    (fun t => merge t.1 t.2)
    ⟨fun _ _ h => Prod.ext (merge_inj h).1 (merge_inj h).2,fun w => by
      obtain ⟨u,v,h⟩ := unmerge w;exact ⟨(u,v),h.symm⟩⟩
  have k (u : Label X) (v : Label Y) : coeff (pair f g) (merge u v)=coeff f u*coeff g v := by
    unfold coeff
    rw [shift_pair]
    simp only [bracket,Fintype.sum_prod_type,pair,map_mul,sum_mul_sum]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    ring
  rw [alpha,← Equiv.sum_comp e _,Fintype.sum_prod_type]
  simp only [energy,e,Equiv.ofBijective_apply,k,norm_mul,mul_pow,← sum_mul,← mul_sum,
    Fintype.card_prod,Nat.cast_mul,alpha,div_mul_div_comm]

end
end AbelPauli
#print axioms AbelPauli.ray_joint
#print axioms AbelPauli.alpha_pair
