import AncGauss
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
namespace Ancilla
local notation "𝔽" => ZMod p
local notation "χ" => ZMod.stdAddChar

theorem discard_left {D : Op X (Z×Y)} (g : Gate s D) (η : Z → ℂ)
    (v : ∀ i,D (point i)=pair η (A (point i))) : Gate s A := by
  obtain ⟨I,i,F,h,u⟩ := g
  refine ⟨I×Z,inferInstance,_,h.seq (.free .read),fun θ ⟨j,w⟩ => ?_⟩
  obtain ⟨a,d⟩ := u θ j
  refine ⟨a*η w,basis_ext fun x => ?_⟩
  simp only [d,LinearMap.comp_apply,LinearMap.smul_apply,map_smul,v,mul_smul]
  rfl

omit [AddCommGroup X] [Fintype X] in
theorem pulse {P : X → Prop} {b : 𝔽} (h : p≠2) (n : b≠0)
    (g : gauss b= -gauss (1:𝔽)) (x : X) (y : 𝔽) (u : ℂ) :
    let a := if P x then b else 1
    χ (y^2/(4*a))*(normal 𝔽*∑ i : 𝔽,χ (y*i)*(χ (a*i^2)*(normal 𝔽*u)))=
      (normal 𝔽*(normal 𝔽*gauss (1:𝔽)))*((if P x then -1 else 1)*u) := by
  dsimp only
  let a := if P x then b else 1
  have t : a≠0 := by unfold a;split;exact n;exact one_ne_zero
  have e : χ (y^2/(4*a))*(∑ i : 𝔽,χ (y*i)*χ (a*i^2))=gauss a := shift_square h t _
  change χ (y^2/(4*a))*(normal 𝔽*∑ i : 𝔽,χ (y*i)*(χ (a*i^2)*(normal 𝔽*u)))=_
  simp_rw [← mul_assoc _ _ (normal 𝔽*u)]
  rw [← sum_mul]
  have w : gauss a=(if P x then -1 else 1)*gauss (1:𝔽) := by
    by_cases q : P x <;> simp [a,q,g]
  rw [w] at e
  linear_combination (normal 𝔽)^2*u*e

theorem sign (s : Bench p) (e : Elementary p X) (P : X → Prop) :
    Gate s (diag (fun x => if P x then (-1:ℂ) else 1)) := by
  by_cases h : p=2
  · exact signs s e (.inl h) P
  obtain ⟨b,n,g⟩ := opposite h
  let a (x : X) := if P x then b else 1
  let r (t : 𝔽×X) := χ (a t.2*t.1^2)
  let w (t : 𝔽×X) := χ (t.1^2/(4*a t.2))
  have d := field_site p
  have t (x : 𝔽) : χ x^period p=1 := by
    rw [period,if_neg h]
    exact char_root d _ _
  have m : Move s (fun x : X => ((0:𝔽),x)) :=
    ((Move.store s X d).seq (Move.swap s X 𝔽)).replace fun _ => rfl
  have f := (turn s (fourier p)).side X
  have v := (Gate.seq m f).seq (phase_table s (both d e) r (fun _ => t _))
  have c := (v.seq f).seq (phase_table s (both d e) w (fun _ => t _))
  refine discard_left c (fun _ => normal 𝔽*(normal 𝔽*gauss (1:𝔽))) fun x => ?_
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    push_point,point_pair,extend_pair,diag_point]
  funext ⟨y,u⟩
  change w (y,u)*(normal 𝔽*∑ i : 𝔽,χ (y*i)*(r (i,u)*
    ((fourier p).map.toLinearMap (point 0) i*point x u)))=_
  simp only [fourier_point,mul_zero,AddChar.map_zero_eq_one,mul_one]
  have l : (if P u then (-1:ℂ) else 1)*point x u=(if P x then -1 else 1)*point x u := by
    by_cases q : u=x <;> simp [point,q]
  exact (pulse (P:=P) h n g u y (point x u)).trans (congrArg (_ * ·) l)

end Ancilla

end
end Synthesis
#print axioms Synthesis.Ancilla.discard_left
#print axioms Synthesis.Ancilla.sign
