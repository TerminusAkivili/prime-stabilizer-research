import AbelCut
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

theorem ray_point (x : X) : Ray (point x) := by
  have hn : point x ≠ 0 := fun e => by simpa [point] using congrFun e x
  apply ray_of_size hn
  have sub (c : Dual X) : ((0,c):Label X) ∈ modes (point x) := by
    refine eigen_mem hn (a:=c x) ?_
    funext y
    by_cases h : y=x <;> simp [shift,point,h]
  rw [← AddChar.card_eq (α:=X)]
  exact Fintype.card_le_of_injective (fun c : Dual X => ⟨_,sub c⟩)
    (fun _ _ e => congrArg (fun z : modes (point x) => z.val.2) e)

theorem ray_char (c : Dual X) : Ray (fun x => c x) := by
  have hn : (fun x => c x) ≠ 0 := fun e => dne c 0 (congrFun e 0)
  apply ray_of_size hn
  have sub (x : X) : ((x,0):Label X) ∈ modes (fun y => c y) := by
    refine eigen_mem hn (a:=c x) ?_
    funext y
    simp [shift,AddChar.map_add_eq_mul,mul_comm]
  exact Fintype.card_le_of_injective (fun x : X => ⟨_,sub x⟩)
    (fun _ _ e => congrArg (fun z : modes (fun y => c y) => z.val.1) e)

theorem Terminal.row (h : Terminal (F:X × Y → ℂ)) (p : (Fintype.card X).Prime)
    (x : X) (hn : row F x≠0) : Ray (row F x) := by
  rw [← cut_point] at hn ⊢
  exact h.cut p (ray_point x) hn

def moves (f : X → ℂ) := (modes f).map (AddMonoidHom.fst X (Dual X))

theorem Ray.diff (hf : Ray f) {x y : X} (hx : f x≠0) (hy : f y≠0) : y-x ∈ moves f := by
  by_contra h
  obtain ⟨c,hc,k⟩ := separate _ h
  have he : ((0,c):Label X) ∈ modes f := by
    apply hf.2
    intro v hv
    rw [skew_one]
    exact (k _ ⟨v,hv,rfl⟩).trans (AddChar.map_zero_eq_one v.2).symm
  obtain ⟨a,_,e⟩ := he
  have one (i : X) (hi : f i≠0) : c i=a := by
    apply mul_right_cancel₀ hi
    simpa [shift] using congrFun e i
  apply hc
  rw [sub_eq_neg_add,AddChar.map_add_eq_mul,one _ hy,← one _ hx,back]

theorem move_eq {x y : X} (h : y-x ∈ moves f) :
    ∃ (u : Label X) (a : ℂ), a ≠ 0 ∧ shift u f=a • f ∧ u.2 x*f y = a*f x := by
  obtain ⟨u,⟨a,ha,e⟩,t⟩ := h
  change u.1 = y-x at t
  exact ⟨u,a,ha,e,by simpa [shift,t] using congrFun e x⟩

theorem move_ne {x y : X} (h : y-x ∈ moves f) (hx : f x≠0) : f y≠0 := by
  obtain ⟨u,a,ha,_,e⟩ := move_eq h
  intro t
  rw [t,mul_zero] at e
  exact mul_ne_zero ha hx e.symm

theorem Ray.flat_abs (hf : Ray f) {x y : X} (hx : f x≠0) (hy : f y≠0) :
    ‖f x‖ = ‖f y‖ := by
  obtain ⟨u,a,_,e,t⟩ := move_eq (hf.diff hx hy)
  have k : ‖a‖=1 := by nlinarith [eigen_unit hf.1 e,norm_nonneg a]
  simpa [norm_mul,k,AddChar.norm_apply] using (congrArg norm t).symm

theorem Ray.full (hf : Ray f) (p : (Fintype.card X).Prime)
    {x y : X} (hn : x≠y) (hx : f x≠0) (hy : f y≠0) (z : X) : f z≠0 := by
  letI : Fact (Fintype.card X).Prime := ⟨p⟩
  have e : AddSubgroup.zmultiples (y-x)=⊤ := by
    apply AddSubgroup.eq_top_of_card_eq
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_zmultiples,
      addOrderOf_eq_prime (p:=Fintype.card X) card_nsmul_eq_zero (sub_ne_zero.mpr hn.symm)]
  have l := AddSubgroup.zmultiples_le.mpr (hf.diff hx hy)
  rw [e] at l
  exact move_ne (l (AddSubgroup.mem_top (z-x))) hx

end
end AbelPauli
#print axioms AbelPauli.ray_point
#print axioms AbelPauli.Ray.full
