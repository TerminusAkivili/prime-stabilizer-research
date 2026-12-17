import SynthPlace
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
    [AddCommGroup Z] [Fintype Z] {f g : X → ℂ} {A : Op X Y} {B : Op Y Z}
    {u : Label X}
open Postselect (Triple cubic)
open RegisterPath (normal normal_sq normal_ne)
open Planar (cubicUnit unit_cubic)
variable {s : Bench p} {I J : Type} [Fintype I] [Fintype J]
    {F : s.Θ → I → Op X Y} {G : s.Θ → J → Op Y Z}

variable {T : Op X X}

/- The complete fiber over e 0 is reserved for the selected levels. -/
omit [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] in
theorem addresses [Zero X] (e : X ↪ Y) : ∃ j : Y ↪ X×Y,
    (∀ i,j (e i)=(i,e 0)) ∧ ∀ y∉Set.range e,j y=(0,y) := by
  let f (y : Y) : X×Y := if y∈Set.range e then (Function.invFun e y,e 0) else (0,y)
  have b (i : X) : f (e i)=(i,e 0) := by
    simp [f,Function.leftInverse_invFun e.injective i]
  let g (a : X×Y) := if a.2=e 0 then e a.1 else a.2
  have l : Function.LeftInverse g f := by
    intro y
    by_cases h : y∈Set.range e
    · obtain ⟨i,rfl⟩ := h;simp [b,g]
    · have t : y≠e 0 := fun v => h ⟨0,v.symm⟩
      simp only [f,h,if_false,g,t]
  exact ⟨⟨f,l.injective⟩,b,fun y n => if_neg n⟩

theorem place_gate (e : X ↪ Y) (d : Elementary p X) (a : Elementary p Y)
    (h : Gate s (control (fun y => y=e 0) T)) : Gate s (place e T) := by
  obtain ⟨j,g,k⟩ := addresses e
  refine h.compress a a (both d a) j.injective j.injective fun y => ?_
  rw [← push_point j y]
  refine pushed_eq j.injective (fun z => ?_) (fun z v => ?_)
  · by_cases v : z∈Set.range e
    · obtain ⟨i,rfl⟩ := v
      have l : column (push j (point y)) (e 0)=point y ∘ e :=
        funext fun t => by
          change push j (point y) (t,e 0)=point y (e t)
          rw [← g,pushed j.injective]
      rw [g,place_in]
      change column (control _ _ _) _ i=_
      rw [control_column,if_pos rfl,l]
    · have r : z≠e 0 := fun t => v ⟨0,t.symm⟩
      rw [k _ v,place_out _ _ v]
      change column (control _ _ _) z 0=_
      rw [control_column,if_neg r]
      change push j (point y) (0,z)=_
      rw [← k _ v,pushed j.injective]
  · obtain ⟨i,z⟩ := z
    have r : z≠e 0 := by rintro rfl;exact v ⟨_,g i⟩
    change column (control _ _ _) z i=_
    rw [control_column,if_neg r]
    exact pushed_off _ _ v

theorem root_modulus (h : z^period p=1) : ‖z‖=1 := by
  obtain ⟨k,_,rfl⟩ := root_order h
  rw [norm_pow,root_norm,one_pow]

theorem place_mixing (s : Bench p) (e : X ↪ Y) (a : Elementary p X) (b : Elementary p Y)
    (F : Clifford X X) (d : ∀ x,f x^period p=1)
    (l : InRing p (array (mixing F f))) : Step s (place e (mixing F f)) := by
  refine ⟨place_preserves e (mixing_gram F (fun x => root_modulus (d x))),place_inRing e l,?_⟩
  rw [adj_place,adj_mixing]
  exact place_gate e a b (control_mixing s a b _ F fun x => by rw [← map_pow,d,map_one])

end
end Synthesis
#print axioms Synthesis.place_gate
#print axioms Synthesis.place_mixing
