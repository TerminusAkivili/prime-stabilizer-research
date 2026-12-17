import AbelOrbit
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

def bar {M : Type} (f : M → ℂ) := fun x => conj (f x)

@[simp] theorem bar_bar {M : Type} (g : M → ℂ) : bar (bar g)=g := by
  funext i;simp [bar]

@[simp] theorem bar_add {M : Type} (f g : M → ℂ) : bar (f+g)=bar f+bar g := by
  funext i;simp [bar]

@[simp] theorem bar_scale {M : Type} (c : ℂ) (f : M → ℂ) :
    bar (c • f)=conj c • bar f := by funext i;simp [bar]

theorem bar_shift (u : Label X) (f : X → ℂ) :
    bar (shift u f)=shift (mirror X u) (bar f) := by
  funext i
  simp [shift,bar,mirror]
  exact .inl (AddChar.map_neg_eq_conj _ _).symm

omit [AddCommGroup X] in
theorem bar_gram (f g : X → ℂ) : bracket (bar f) (bar g)=conj (bracket f g) := by
  simp only [bracket,bar,map_sum,map_mul]

theorem bar_visibility (f : X → ℂ) (u : Label X) :
    visibility (bar f) (mirror X u)=visibility f u := by
  have t : mass (bar f)=mass f := by simp [mass,bar]
  rw [visibility,energy,coeff,← bar_shift,bar_gram,RCLike.norm_conj,t]
  rfl

def Clifford.conjugate (T : Clifford X Y) : Clifford X Y where
  map := {
    toFun f := bar (T.map (bar f))
    invFun f := bar (T.map.symm (bar f))
    left_inv f := by simp
    right_inv f := by simp
    map_add' f g := by simp
    map_smul' c f := by simp }
  lab := ((mirror X).trans T.lab).trans (mirror Y)
  gram f g := by
    change bracket (bar (T.map (bar f))) (bar (T.map (bar g)))=_
    rw [bar_gram,T.gram,bar_gram,starRingEnd_self_apply]
  act v := by
    obtain ⟨c,n,h⟩ := T.act (mirror X v)
    refine ⟨conj c,by simpa using n,fun f => ?_⟩
    change shift (mirror Y (T.lab (mirror X v))) (bar (T.map (bar f)))=
      conj c • bar (T.map (bar (shift v f)))
    rw [← bar_shift,h,bar_scale,bar_shift]

theorem Orbit.conjugate {g : Y → ℂ} (h : Orbit f g) : Orbit (bar f) (bar g) := by
  obtain ⟨T,c,n,rfl⟩ := h
  refine ⟨T.conjugate,conj c,by simpa using n,?_⟩
  change _=conj c • bar (T.map (bar (bar f)))
  rw [bar_bar,bar_scale]

end
end AbelPauli
#print axioms AbelPauli.bar_visibility
#print axioms AbelPauli.Orbit.conjugate
