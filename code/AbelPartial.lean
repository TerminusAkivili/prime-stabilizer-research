import AbelTranscript
import PureRefinement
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

def PureMarginal {J : Type} [Fintype J] {M : Type} (v : J → M → ℂ) (y : M → ℂ) :=
  ∃ t : ℂ, ∀ i j, PureRefinement.density v i j = t * y i * conj (y j)

theorem PureMarginal.refine {M : Type} {y : M → ℂ} {v : J → M → ℂ}
    (h : PureMarginal v y) (n : y≠0) (j : J) : ∃ c : ℂ,v j=c • y := by
  obtain ⟨t,e⟩ := h
  obtain ⟨c,d⟩ := PureRefinement.refine_pure v y t e (Function.ne_iff.mp n)
  exact ⟨c j,funext (d j)⟩

theorem PureMarginal.orbit {y : T → ℂ} {v : J → T → ℂ} (h : PureMarginal v y) (n : y≠0)
    (j : J) : v j=0 ∨ Orbit y (v j) := by
  obtain ⟨c,q⟩ := h.refine n j
  rw [q]
  by_cases z : c=0
  · exact .inl (by rw [z,zero_smul])
  exact .inr (Orbit.scale y z)

variable {D : Set (X → ℂ)} {weak : Op X T → Prop}

def Erases (D : Set (X → ℂ)) (weak ok : Op X T → Prop) :=
  ∀ G,weak G → (∀ f∈D,G f=0) ∨ ok G

theorem Run.trim (r : Run p weak A a) (h : Erases D weak ok) :
    ∃ b,Run p ok A b ∧ ∀ f∈D, a f=b f := by
  induction r with
  | quit A => exact ⟨_,.quit A,fun _ _ => rfl⟩
  | accept G e =>
    rcases h G e with z|t
    · exact ⟨_,.quit G,fun f n => (mass_zero _).mpr (z f n)⟩
    exact ⟨_,.accept G t,fun _ _ => rfl⟩
  | step A m v ih =>
    choose b t e using ih
    exact ⟨_,.step A m t,fun f n => sum_congr rfl fun i _ => e i f n⟩

theorem Static.trim (r : Static p weak a) (h : Erases D weak ok) :
    ∃ b,Static p ok b ∧ ∀ f∈D, a f=b f := by
  obtain ⟨J,d,G,E,q,w,e⟩ := r
  let H := E.filter fun j => ok (G j)
  refine ⟨fun f => ∑ j∈H,mass (G j f),⟨J,d,G,H,q,fun _ hi => (mem_filter.mp hi).2,
    fun f => rfl⟩,fun f n => ?_⟩
  rw [e]
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro j hj b
  exact (mass_zero _).mpr (((h _ (w _ hj)).resolve_right (fun k => b
    (mem_filter.mpr ⟨hj,k⟩))) _ n)

end
end AbelPauli
#print axioms AbelPauli.PureMarginal.orbit
#print axioms AbelPauli.Run.trim
#print axioms AbelPauli.Static.trim
