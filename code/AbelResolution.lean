import AbelPotential
import AbelRandom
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

variable {T : Type} [AddCommGroup T] [Fintype T] {J : Type} [Fintype J]
    {p : ℕ} {ok : Op X T → Prop} {a : (X → ℂ) → ℝ}

variable {I : Type} [Fintype I] {s : Code X} {t : I → Code X} {F : J → Op X Y}
    {K : AddSubgroup (Label X)} {D : Finset J} {c : ℝ}

/-- A full list of signs for an unsigned check space. -/
structure Resolution (K : AddSubgroup (Label X)) (t : I → Code X) : Prop where
  group : ∀ i,(t i).group=K
  sum : ∀ g,∑ i,(t i).proj g=g

theorem Resolution.split (r : Resolution K t) (e : K≤checks A) (f : X → ℂ) :
    mass (A f)=∑ i,mass (A ((t i).proj f)) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,← bracket_self]
  conv_lhs =>
    arg 2;rhs;rw [← r.sum f]
  rw [map_sum,bracket_summands]
  apply sum_congr rfl
  intro i _
  rcases (t i).select (A:=A) (by rw [r.group];exact e) with h|h
  · rw [h,bracket_self]
  have z : A ((t i).proj f)=0 := show A.comp (t i).proj f=0 by rw [h];rfl
  rw [z,(mass_zero _).mpr rfl]
  simp [bracket]

omit [Fintype J] in
theorem Resolution.on_set (r : Resolution K t) (G : J → Op X T) (D : Finset J)
    (e : ∀ j,G j≠0 → checks (G j)=K) (f : X → ℂ) :
    ∑ j ∈ D,mass (G j f) = ∑ i,∑ j ∈ D,mass (G j ((t i).proj f)) := by
  rw [sum_comm (s:=univ) (t:=D)]
  apply sum_congr rfl
  intro j _
  by_cases z : G j=0
  · simp only [z,LinearMap.zero_apply,(mass_zero _).mpr rfl,sum_const_zero]
  exact r.split (e j z).ge f

theorem Regular.portion {G : J → Op X T} (r : Regular G) (D : Finset J) (f : X → ℂ) :
    ∑ j ∈ D,mass (G j f) ≤ mass f :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun _ _ _ => mass_nonneg _)).trans_eq
    (r.balanced.total f)

def GoodRecord (ok : Op X T → Prop) (s : Code X) (A : Op X T) :=
  Live A ∧ s.supports A ∧ checks A=s.group ∧ ok A

/-- Either the fixed family never succeeds, or its entire score is
bounded by summing the successful sectors in one unsigned code. -/
theorem Static.sectors (r : Static p ok a) (o : Unlocked ok) :
    a=0 ∨ ∃ K : AddSubgroup (Label X), K≤perp K ∧
      Fintype.card K * Fintype.card T=Fintype.card X ∧
      (∃ A,Live A ∧ ok A ∧ checks A=K) ∧
      ∀ {I : Type} [Fintype I] {t : I → Code X},Resolution K t →
      ∀ f (v : I → ℝ),(∀ i,0≤v i) →
      (∀ i A,GoodRecord ok (t i) A → A f≠0 → mass ((t i).proj f)≤v i) →
      a f≤∑ i,v i := by
  obtain ⟨J,d,G,D,b,m,l⟩ := r
  have g := b.regular
  by_cases y : ∃ j ∈ D,G j≠0
  · obtain ⟨k,hk,nk⟩ := y
    have z := Live.mk (g.safe k) nk
    have e (j) (p : G j≠0) := g.parallel.checks_eq p nk
    refine Or.inr ⟨checks (G k),z.iso,z.clear (o _ z (m k hk)),⟨_,z,m k hk,rfl⟩,?_⟩
    intro I _ t h f v nv w
    rw [l,h.on_set G D e]
    apply sum_le_sum
    intro i _
    by_cases u : ∃ j ∈ D,G j ((t i).proj f)≠0
    · obtain ⟨j,hj,n⟩ := u
      have p : G j≠0 := fun a => n (by rw [a];rfl)
      have q : (t i).supports (G j) :=
        ((t i).select (by rw [h.group,e j p])).resolve_right
          fun x => n (show (G j).comp (t i).proj f=0 by rw [x];rfl)
      exact (g.portion D _).trans (w i (G j) ⟨⟨g.safe j,p⟩,q,(e j p).trans (h.group i).symm,m j hj⟩
        (by rwa [← q]))
    push Not at u
    rw [sum_eq_zero (fun j hj => (mass_zero _).mpr (u j hj))]
    exact nv i
  push Not at y
  left
  funext f
  rw [l]
  exact sum_eq_zero fun j hj => (mass_zero _).mpr (by rw [y j hj];rfl)

end
end AbelPauli
#print axioms AbelPauli.Static.sectors
