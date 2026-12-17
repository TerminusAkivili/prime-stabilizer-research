import AbelResolution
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

def Based (K : AddSubgroup (Label X)) (ok : Op X T → Prop) (A : Op X T) :=
  K≤checks A ∧ ok A

theorem Based.clear (K : AddSubgroup (Label X)) (h : Unlocked ok) :
    Unlocked (Based K ok) := fun A l e => h A l e.2

theorem Static.weaken {ok' : Op X T → Prop} (h : Static p ok a) (i : ∀ A,ok A → ok' A) :
    Static p ok' a := by
  obtain ⟨J,d,F,D,b,g,u⟩ := h
  exact ⟨J,d,F,D,b,fun j hj => i _ (g j hj),u⟩

def Preset (p : ℕ) (t : I → Code X) (ok : Op X T → Prop) (a : (X → ℂ) → ℝ) :=
  ∃ (J : Type) (_ : Fintype J) (G : J → Op X T) (D : Finset (I×J)),Schedule p G ∧
    (∀ u ∈ D,ok ((G u.2).comp (t u.1).proj)) ∧
    ∀ f,a f=∑ u ∈ D,mass (G u.2 ((t u.1).proj f))

theorem Preset.based (h : Preset p t ok a) (r : Resolution K t)
    (d : Schedule p (fun i => (t i).proj)) : Static p (Based K ok) a := by
  obtain ⟨J,b,G,D,s,w,u⟩ := h
  refine ⟨I×J,_,_,D,d.seq s,fun y hy => ⟨?_,w y hy⟩,u⟩
  rw [← r.group y.1,← (t y.1).leg_check]
  exact checks_le _ _

theorem Static.start (h : Static p (Based K ok) a) (r : Resolution K t) :
    Preset p t ok a := by
  obtain ⟨J,b,G,D,s,w,u⟩ := h
  let R := (univ ×ˢ D).filter fun y : I×J => (t y.1).supports (G y.2)
  refine ⟨J,b,G,R,s,?_,fun g => ?_⟩
  · rintro ⟨i,j⟩ e
    obtain ⟨q,m⟩ := mem_filter.mp e
    have z : (G j).comp (t i).proj=G j := LinearMap.ext m
    dsimp only;rw [z];exact (w j (mem_product.mp q).2).2
  rw [u]
  unfold R
  rw [sum_filter,sum_product,sum_comm (s:=univ) (t:=D)]
  apply sum_congr rfl
  intro j hj
  rw [r.split (w j hj).1]
  apply sum_congr rfl
  intro i _
  dsimp only;split
  · rfl
  rename_i n
  have e := ((t i).select (A:=G j) (by rw [r.group];exact (w j hj).1)).resolve_left n
  exact (mass_zero _).mpr (show (G j).comp (t i).proj g=0 by rw [e];rfl)

end
end AbelPauli
#print axioms AbelPauli.Preset.based
#print axioms AbelPauli.Static.start
