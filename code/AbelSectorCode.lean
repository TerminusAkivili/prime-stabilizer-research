import AbelSchedule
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

structure Code (X : Type) [AddCommGroup X] [Fintype X] where
  group : AddSubgroup (Label X)
  sign : Lift group

def Code.proj (s : Code X) := s.sign.proj 0
def Code.supports (s : Code X) (A : Op X Y) := ∀ f,A (s.proj f)=A f

namespace Code
variable (s t : Code X)

theorem nonzero : s.proj≠0 := s.sign.nonzero 0
theorem fix (f : X → ℂ) : s.proj (s.proj f)=s.proj f := s.sign.idem _ _
theorem adjoint (f g : X → ℂ) :
    bracket (s.proj f) g=bracket f (s.proj g) :=
  (s.sign.adjoint 0 f g).trans (s.sign.on_left 0 f g).symm

theorem mass_at (f : X → ℂ) : bracket f (s.proj f)=(mass (s.proj f):ℂ) :=
  s.sign.spectral_weight 0 f

theorem leg : Live s.proj := ⟨s.sign.safe 0,s.nonzero⟩
theorem leg_check : checks s.proj=s.group := s.sign.checks 0

theorem active : ∃ f,s.proj f≠0 := by
  by_contra! h
  exact s.nonzero (LinearMap.ext h)

omit [AddCommGroup Y] [Fintype Y] in
theorem acts_on (h : s.supports A) (u : s.group) (f : X → ℂ) :
    A (shift u f)=s.sign.phase 0 u • A f := by
  rw [← h (shift _ _),proj,proj_check,map_smul]
  exact congrArg _ (h f)

theorem forces (h : s.supports A) : s.group ≤ checks A := by
  intro u hu
  rw [check_iff,link_iff]
  refine ⟨_,inv_ne_zero (s.sign.phase_ne 0 ⟨u,hu⟩),fun f => ?_⟩
  rw [shift_zero,s.acts_on h ⟨u,hu⟩,inv_smul_smul₀ (s.sign.phase_ne _ _)]

/-- If a branch has already measured the unsigned code, a new test
of its signs either leaves the map unchanged or kills it identically. -/
theorem select (i : s.group ≤ checks A) : s.supports A ∨ A.comp s.proj=0 := by
  by_cases z : A.comp s.proj=0
  · exact Or.inr z
  obtain ⟨f,e⟩ : ∃ f,A (s.proj f)≠0 := by
    by_contra! k
    exact z (LinearMap.ext k)
  have t (u : s.group) := acts (i u.property) e (s.sign.eigen 0 f u)
  left
  intro g
  rw [proj,Lift.on_vec,map_smul,map_sum]
  simp only [map_smul,t,inv_smul_smul₀ (s.sign.phase_ne _ _),sum_const,card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ]
  exact inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero) _

theorem include_of_test (h : s.supports t.proj) (f : X → ℂ) :
    s.proj (t.proj f)=t.proj f := by
  apply bracket_ext
  intro g
  rw [← s.adjoint,← t.adjoint,h,t.adjoint]

theorem ratio (h : s.supports A) (p : Live A) (e : checks A=s.group) :
    ∃ c : ℝ,0<c ∧ Factor A s.proj c := by
  obtain ⟨l,c,hc,x,q⟩ := p.effect
  have a : ∃ g,A g≠0 := by by_contra! z; exact p.ne (LinearMap.ext z)
  obtain ⟨g,ng⟩ := a
  have eq : l.proj 0=s.proj := by
    have aux (H : AddSubgroup (Label X)) (b : Lift H) (v : H=s.group)
        (t : ∀ (u : H) f,A (shift u f)=b.phase 0 u • A f) : b.proj 0=s.proj := by
      subst H
      have y (u : s.group) := scalar_unique ng ((t u g).symm.trans (s.acts_on h u g))
      apply LinearMap.ext;intro f
      rw [b.on_vec,proj,s.sign.on_vec]
      simp only [y]
    exact aux _ l e q
  exact ⟨c,hc,eq ▸ x⟩

omit [AddCommGroup Y] in
theorem factor (t : ℝ) (e : Factor A s.proj t) (f : X → ℂ) :
    mass (A f)=t*mass (s.proj f) := e.mass_eq s.mass_at f
end Code

end
end AbelPauli
#print axioms AbelPauli.Code.ratio
#print axioms AbelPauli.Code.select
