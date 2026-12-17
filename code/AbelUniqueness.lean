import AbelExactDecoder
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
variable {A : Op X Y} {B : Op Y Z} {u a : Label X} {v b : Label Y} {w : Label Z}

theorem skew_ext (h : ∀ t,skew u t=skew a t) : u=a := by
  apply sub_eq_zero.mp
  apply (perfect _).mp
  rw [sub_eq_add_neg,AddChar.eq_zero_iff]
  intro t
  rw [skew_hom,h,← skew_hom,add_neg_cancel,skew_zero]

def labelEquiv (f : Label X → Label X) (h : ∀ u v,skew (f u) (f v)=skew u v) :
    Label X ≃+ Label X := by
  have i : Function.Injective f := fun x y e => skew_ext fun t => by rw [← h x t,← h y t,e]
  have j := Fintype.bijective_iff_injective_and_card f |>.mpr ⟨i,rfl⟩
  refine { Equiv.ofBijective f j with map_add' := ?_ }
  intro x y
  refine skew_ext fun v => ?_
  obtain ⟨z,rfl⟩ := j.surjective v
  change skew (f (x+y)) (f z)=skew (f x+f y) (f z)
  rw [h,skew_hom,skew_hom,h,h]

variable {s : Code X} {G : Op X Y}

theorem ExactDecoder.unique (k : ExactDecoder s A) (d : ExactDecoder s G) :
    ∃ T : Clifford Y Y,∀ f,T.map (A f)=G f := by
  let H := G.comp (adj A)
  have fire (f : X → ℂ) : H (A f)=G f := by
    rw [show H=G.comp (adj A) from rfl,LinearMap.comp_apply,k.reset,d.support]
  have m (x y : Y → ℂ) : bracket (H x) (H y)=bracket x y := by
    obtain ⟨x,rfl⟩ := k.onto x
    obtain ⟨y,rfl⟩ := k.onto y
    rw [fire,fire,d.iso,k.iso]
  have axes (u : Label Y) : ∃ v,links H u v := by
    obtain ⟨a,t⟩ := k.to_any u
    have p := t.in_source k.live
    rw [k.tested,← d.tested] at p
    obtain ⟨v,e⟩ := d.live.from p
    obtain ⟨c,n,he⟩ := link_iff.mp t
    obtain ⟨r,b,j⟩ := link_iff.mp e
    refine ⟨v,link_iff.mpr ⟨r/c,div_ne_zero b n,?_⟩⟩
    intro f
    obtain ⟨f,rfl⟩ := k.onto f
    rw [fire,he,map_smul,fire,j,smul_smul,div_mul_cancel₀ _ n]
  choose l p using axes
  have ne : H≠0 := by
    intro e
    exact d.live.ne (LinearMap.ext fun f => (fire f).symm.trans (by rw [e];rfl))
  exact ⟨⟨unitaryEquiv H m rfl,labelEquiv l (fun x y => ((p x).skew (p y) ne).symm),
    m,fun v => link_iff.mp (p v)⟩,fire⟩

end
end AbelPauli
#print axioms AbelPauli.ExactDecoder.unique
