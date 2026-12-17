import AbelClock
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

theorem Ray.rename (h : Ray f) (e : Y ≃+ X) : Ray (fun y => f (e y)) :=
  (Clifford.rename e.symm).ray h

theorem Ray.swap {F : X × Y → ℂ} (h : Ray F) :
    Ray (fun t : Y × X => F (t.2,t.1)) := h.rename AddEquiv.prodComm

def along {I J K : Type} (A : (I → ℂ) →ₗ[ℂ] (J → ℂ)) (F : I × K → ℂ) (t : J × K) :=
  A (column F t.2) t.1

def Safe (A : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) :=
  ∀ (Z : Type) [AddCommGroup Z] [Fintype Z] (F : X × Z → ℂ),
    Ray F → along A F ≠ 0 → Ray (along A F)

variable {A : (X → ℂ) →ₗ[ℂ] (Y → ℂ)} {B : (Y → ℂ) →ₗ[ℂ] (Z → ℂ)}

omit [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Fintype X] [Fintype Y] [Fintype Z] in
theorem along_zero (A : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) : along A (0 : X × Z → ℂ) = 0 := by
  funext t
  exact congrFun (A.map_zero) t.1

theorem Safe.comp (h : Safe B) (e : Safe A) : Safe (B.comp A) := by
  intro W _ _ F hf hn
  change along B (along A F) ≠ 0 at hn
  exact h W _ (e W _ hf (fun k => hn (by rw [k,along_zero]))) hn

theorem Safe.scale (h : Safe A) (c : ℂ) : Safe (c • A) := by
  intro W _ _ F hf hn
  change c • along A F ≠ 0 at hn
  exact (h W F hf (fun z => hn (by rw [z,smul_zero]))).scale (fun z => hn (by rw [z,zero_smul]))

theorem Safe.on_vec (h : Safe A) (r : Ray f) (ne : A f≠0) : Ray (A f) := by
  let v := point (0:Bit)
  have w : Ray v := ray_point _
  have e : along A (pair f v)=pair (A f) v := by
    funext ⟨x,y⟩
    have k : column (pair f v) y=v y • f := funext (fun _ => mul_comm _ _)
    rw [along,k,map_smul];exact mul_comm _ _
  have t := h _ _ (r.tensor w)
  rw [e] at t
  exact (t (pair_ne ne w.1)).parts.1

omit [Fintype X] [Fintype Y] in
theorem merge_column (u : Label X) (v : Label Y) (F : X × Y → ℂ) (y : Y) :
    column (shift (merge u v) F) y = v.2 y • shift u (column F (y+v.1)) := by
  funext x; simp [column,shift,merge,left,right];ring

omit [Fintype X] [Fintype Y] in
theorem merge_inj {u a : Label X} {v b : Label Y} (e : merge u v = merge a b) :
    u=a ∧ v=b := by
  have k : u=a := by
    apply Prod.ext
    · simpa [merge,left,right] using congrArg (fun t : Label (X × Y) => t.1.1) e
    apply DFunLike.ext
    intro x
    simpa [merge,left,right] using congrArg (fun t : Label (X × Y) => t.2 (x,0)) e
  subst a
  exact ⟨rfl,right_inj X Y (add_left_cancel e)⟩

theorem Clifford.safe (T : Clifford X Y) : Safe T.map.toLinearMap := by
  intro W _ _ F hf hn
  apply ray_of_size hn
  let G := along T.map.toLinearMap F
  have me (u : Label X) (v : Label W) (m : merge u v ∈ modes F) :
      merge (T.lab u) v ∈ modes G := by
    obtain ⟨a,ha,t⟩ := m
    obtain ⟨b,hb,k⟩ := T.act u
    refine ⟨b*a,mul_ne_zero hb ha,?_⟩
    funext ⟨y,w⟩
    have e := congrArg (fun f => column f w) t
    change column (shift _ F) w = a • column F w at e
    rw [merge_column] at e
    have s : column (shift (merge (T.lab u) v) G) w = (b*a) • T.map (column F w) := by
      rw [merge_column]
      change v.2 w • shift (T.lab u) (T.map (column F (w+v.1))) = _
      rw [k,smul_comm (v.2 w),← map_smul,e,map_smul,mul_smul]
    exact congrFun s y
  choose u v e using fun t : modes F => unmerge t.val
  have sz : Fintype.card (Y × W)=Fintype.card (modes F) := by
    rw [hf.size,Fintype.card_prod,Fintype.card_prod,T.size]
  rw [sz]
  exact Fintype.card_le_of_injective (fun z => ⟨_,me (u z) (v z) (e z ▸ z.property)⟩)
    (by
      intro x y h
      have j := merge_inj (congrArg (fun z : modes G => z.val) h)
      apply Subtype.ext
      rw [e x,e y,T.lab.injective j.1,j.2])

end
end AbelPauli
#print axioms AbelPauli.Clifford.safe
#print axioms AbelPauli.Safe.on_vec
