import AbelPrime
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

theorem safe_diag (h : Ray f) : Safe (diag f) := by
  let E : X →+ X × X := (AddMonoidHom.id X).prod (AddMonoidHom.id X)
  have k : push E 0 f = matrix (diag f) := by
    funext ⟨x,y⟩
    by_cases e : x=y
    · subst y
      have t : Function.Injective E := fun _ _ h => congrArg Prod.fst h
      have p := push_at E 0 t f x
      simpa [E,matrix,diag,point] using p
    have ne : ¬∃ z, (x,y)=0+E z := by
      rintro ⟨z,hz⟩
      rw [zero_add] at hz
      exact e ((congrArg Prod.fst hz).trans (congrArg Prod.snd hz).symm)
    simp [push_off E 0 f _ ne,matrix,diag,point,Ne.symm e]
  apply safe_of_matrix
  rw [← k]
  exact (push_safe _ _).on_vec h

def sumFirst (X Y : Type) [Fintype X] : Op (X × Y) Y where
  toFun F y := ∑ x,F (x,y)
  map_add' _ _ := by funext y;simp [sum_add_distrib]
  map_smul' _ _ := by funext y;simp [mul_sum]

theorem safe_sum (X Y : Type) [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] :
    Safe (sumFirst X Y) := by
  have k : sumFirst X Y=push (AddMonoidHom.snd X Y) 0 := by
    apply LinearMap.ext;intro F;funext y
    simp [sumFirst,push,kernel,Fintype.sum_prod_type,ite_mul]
  rw [k];exact push_safe _ _

theorem full_ray (hn : f ≠ 0) (e : ∀ x : X, ∃ c : Dual X, (x,c) ∈ modes f) : Ray f := by
  choose c k using e
  apply ray_of_size hn
  exact Fintype.card_le_of_injective (fun x => ⟨_,k x⟩) fun _ _ t =>
    congrArg (fun z : modes f => z.val.1) t

theorem quad_ray (c : Dual Y) (q : X → Y) (L : X → X →+ Y)
    (e : ∀ x y, q (x+y)=q x+q y+L x y) : Ray (fun x => c (q x)) := by
  have hn : (fun x => c (q x)) ≠ 0 := fun t => dne _ _ (congrFun t 0)
  apply full_ray hn
  intro x
  refine ⟨-(c.compAddMonoidHom (L x)),c (q x),?_,?_⟩
  · intro z
    have t := back c (q x)
    simp [z] at t
  funext y
  change c (L x (-y)) * c (q (y+x))=c (q x) * c (q y)
  rw [add_comm y x,e,map_neg,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,
    mul_left_comm,back,mul_one]

end
end AbelPauli
#print axioms AbelPauli.safe_diag
#print axioms AbelPauli.quad_ray
