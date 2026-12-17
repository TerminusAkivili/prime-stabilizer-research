import PlanarCut
open Finset Real
open scoped Classical
namespace Planar
noncomputable section
variable {α β γ : Type} [Fintype α]

theorem proj_surj [Fintype β] {f : α → β} (hf : Function.Surjective f) :
    projLog f = dim β := by
  have e : univ.image f = univ := by
    ext x
    obtain ⟨y,rfl⟩ := hf x
    simp
  rw [projLog,e,card_univ,dim]

theorem proj_inj {f : α → β} (hf : Function.Injective f) : projLog f = dim α := by
  rw [projLog,card_image_of_injective _ hf,card_univ,dim]

theorem cut_exact [Fintype β] {f : α → β} {g : α → γ}
    (hf : Function.Surjective f) (hg : Function.Injective g) :
    cutLog f g = dim β := by rw [cutLog,proj_surj hf,proj_inj hg,add_sub_cancel_right]

variable {F : Type} [Field F] [Fintype F]

theorem integral_perm (u : Corner) (e : Equiv.Perm (Pair F)) :
    integral4 u (fun i => (e i).1) (fun i => (e i).2) Prod.fst Prod.snd =
    (u.x+u.y-1)*(4*dim F)+(2-2*u.x)*(2*dim F)+(2-2*u.y)*
      cutLog (fun i => ((e i).1,i.2)) (fun i => ((e i).2,i.1)) := by
  have a : Function.Surjective (fun i => (e i).1) :=
    fun x => ⟨_,congrArg Prod.fst (e.apply_symm_apply (x,0))⟩
  have b : Function.Surjective (fun i => (e i).2) :=
    fun x => ⟨_,congrArg Prod.snd (e.apply_symm_apply (0,x))⟩
  have c : Function.Surjective (Prod.fst : Pair F → F) := fun x => ⟨(x,0),rfl⟩
  have d : Function.Surjective (Prod.snd : Pair F → F) := fun x => ⟨(0,x),rfl⟩
  have chart : Function.Surjective (fun i => ((e i).1,(e i).2)) := e.surjective
  have rem {t : Pair F → F} :
      Function.Injective (fun i => ((e i).1,(e i).2,t i)) :=
    fun _ _ h => e.injective (Prod.ext (congrArg (fun z : F × F × F => z.1) h) (congrArg (fun z : F × F × F => z.2.1) h))
  rw [integral4,cut_exact a (fun _ _ h => congrArg Prod.snd h),
    cut_exact b (fun _ _ h => congrArg Prod.snd h),
    cut_exact c rem,cut_exact d rem,cut_exact chart (fun _ _ h => h),dim_prod]
  ring

theorem proj_comp_surj [Fintype β] {a : α → β} (ha : Function.Surjective a) (b : β → γ) :
    projLog (b ∘ a) = projLog b := by
  have h : univ.image a = univ := by
    ext x
    obtain ⟨y,rfl⟩ := ha x
    simp
  rw [projLog,projLog,← image_image,h]

theorem proj_loss (F : Type) [Field F] [Fintype F] (a : Pair F → F)
    (ha : Function.Surjective a) : projLog (fun i => (-a i,a i)) = dim F := by
  let b (x : F) := (-x,x)
  exact (proj_comp_surj ha b).trans (proj_inj (fun _ _ h => congrArg Prod.snd h))

omit [Fintype F] in
theorem first_inj {t : F} (ht : t≠ -1) :
    Function.Injective (fun i => ((shearMap t i).1,i.2)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp [shearMap,PrimeWitness.shear] at h
  obtain ⟨h,rfl⟩ := h
  have nz : 1+t≠0 := by intro e; exact ht (by linear_combination e)
  exact Prod.ext (mul_left_cancel₀ nz (by dsimp; linear_combination h)) rfl

omit [Fintype F] in
theorem last_inj {t : F} (ht : t≠1) :
    Function.Injective (fun i => ((shearMap t i).2,i.1)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp [shearMap,PrimeWitness.shear] at h
  obtain ⟨h,rfl⟩ := h
  have nz : 1-t≠0 := by intro e; exact ht (by linear_combination -e)
  exact Prod.ext rfl (mul_left_cancel₀ nz (by dsimp; linear_combination h))

theorem side_value (two : (2:F)≠0) (t : F) :
    cutLog (fun i => ((shearMap t i).1,i.2)) (fun i => ((shearMap t i).2,i.1)) =
      if special t then dim F else 2*dim F := by
  have ht : (1:F) ≠ -1 := by intro e; apply two; linear_combination e
  rw [cutLog]
  split
  · next h =>
      rcases h with rfl|rfl
      · rw [proj_inj (first_inj ht)]
        have eq : (fun i => ((shearMap (1:F) i).2,i.1)) = (fun i => (-i.1,i.1)) := by
          funext i
          simp [shearMap,PrimeWitness.shear]
        rw [eq,proj_loss F Prod.fst (fun x => ⟨(x,0),rfl⟩)]
        ring
      · rw [proj_inj (last_inj ht.symm)]
        have eq : (fun i => ((shearMap (-1:F) i).1,i.2)) = (fun i => (-i.2,i.2)) := by
          funext i
          simp [shearMap,PrimeWitness.shear]
        rw [eq,proj_loss F Prod.snd (fun x => ⟨(0,x),rfl⟩)]
        ring
  · next h =>
      rw [proj_inj (first_inj (fun e => h (Or.inr e))),
        proj_inj (last_inj (fun e => h (Or.inl e))),dim_prod]
      ring

theorem shear_price_eq {u : Corner} {r : FourChart u} (graph : GraphRule r F)
    (two : (2:F)≠0) (t : F) :
    r.val (site (permK (shearMap t))) =
      exp (((if special t then 2+2*u.y else 4)*dim F)/u.wid) := by
  have add (a b : Pair F) : shearMap t (a+b) = shearMap t a+shearMap t b := by
    ext <;> simp [shearMap,PrimeWitness.shear] <;> ring
  rw [graph _ add,integral_perm,side_value two]
  split <;> congr 2 <;> ring

end
end Planar
#print axioms Planar.shear_price_eq
