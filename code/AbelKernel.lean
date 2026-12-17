import AbelSafe
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

theorem ray_coset (H : AddSubgroup X) (x : X) :
    Ray (fun y => if y-x ∈ H then (1:ℂ) else 0) := by
  let f (y : X) := if y-x ∈ H then (1:ℂ) else 0
  have ne : f ≠ 0 := fun e => by simpa [f] using congrFun e x
  have move (a : X) (ha : a ∈ H) : ((a,0):Label X) ∈ modes f := by
    refine ⟨1,one_ne_zero,?_⟩
    rw [one_smul];funext y
    simp [shift,f,add_sub_right_comm y a x,H.add_mem_cancel_right ha]
  have clock (c : Dual X) (hc : ∀ a ∈ H, c a=1) : ((0,c):Label X) ∈ modes f := by
    refine ⟨c x,dne _ _,?_⟩
    funext y
    by_cases e : y-x∈H
    · have k := hc _ e
      have w : c y=c x := by
        conv_lhs => arg 2; rw [← sub_add_cancel y x]
        rw [AddChar.map_add_eq_mul,k,one_mul]
      simp [shift,f,e,w]
    simp [shift,f,e]
  refine ⟨ne,?_⟩
  rintro ⟨a,c⟩ he
  have ha : a∈H := by
    by_contra t
    obtain ⟨d,hd,k⟩ := separate _ t
    exact hd (by simpa using ((skew_one _ _).mp (he _ (clock d k))).symm)
  have hc : ∀ y∈H,c y=1 := by
    intro y hy
    exact (skew_one _ _).mp (he _ (move y hy))
  simpa using (modes f).add_mem (move _ ha) (clock _ hc)

omit [Fintype Y] in
theorem ray_fiber (e : X →+ Y) (z : Y) (h : ∃ x, e x=z) :
    Ray (fun x => if e x=z then (1:ℂ) else 0) := by
  obtain ⟨y,rfl⟩ := h
  simpa [AddMonoidHom.mem_ker,sub_eq_zero] using ray_coset e.ker y

def bell (X : Type) (t : X × X) : ℂ := if t.1=t.2 then 1 else 0

theorem ray_bell (X : Type) [AddCommGroup X] [Fintype X] : Ray (bell X) := by
  let A := AddMonoidHom.fst X X - AddMonoidHom.snd X X
  simpa [A,sub_eq_zero,bell] using ray_fiber A 0 ⟨0,map_zero _⟩

def switch (U V R S : Type) [AddCommGroup U] [AddCommGroup V] [AddCommGroup R] [AddCommGroup S] :
    (U × V) × R × S ≃+ (U × R) × V × S where
  toFun t := ((t.1.1,t.2.1),t.1.2,t.2.2)
  invFun t := ((t.1.1,t.2.1),t.1.2,t.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def kernel {I J : Type} [Fintype I] (K : I × J → ℂ) : (I → ℂ) →ₗ[ℂ] (J → ℂ) where
  toFun f y := ∑ x, K (x,y)*f x
  map_add' f g := by funext y; simp [mul_add,sum_add_distrib]
  map_smul' c f := by funext y; simp [mul_left_comm,mul_sum]

theorem safe_kernel {K : X × Y → ℂ} (h : Ray K) : Safe (kernel K) := by
  intro W _ _ F hf hn
  let G := fun t => pair K F (switch X X Y W t)
  have e : cut (bell X) G = along (kernel K) F := by
    funext ⟨y,w⟩
    simp [G,along,cut,bracket,Fintype.sum_prod_type,bell,column,switch,pair,kernel,ite_mul]
  rw [← e] at hn ⊢
  exact ((h.tensor hf).rename (switch X X Y W)).cut (ray_bell _) hn

theorem Safe.choi {A : (X → ℂ) →ₗ[ℂ] (Y → ℂ)} (h : Safe A) :
    along A (bell X) ≠ 0 → Ray (along A (bell X)) :=
  h X _ (ray_bell X)

end
end AbelPauli
#print axioms AbelPauli.ray_coset
#print axioms AbelPauli.safe_kernel
