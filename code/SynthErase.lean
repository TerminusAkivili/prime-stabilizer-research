import SynthDiagonal
import SynthPick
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

theorem PostMap.equal (h : PostMap s A) {T : Op X Y}
    (e : ∀ x,A (point x)=T (point x)) : PostMap s T := basis_ext e ▸ h

theorem PostMap.erase (s : Bench p) (X Y : Type) [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] : PostMap s (sumFirst X Y) := by
  have h := ((turn s (Clifford.fourier X)).side Y).pick.seq (PostMap.read s 0 Y)
  refine h.proportional (normal_ne X) ?_
  apply LinearMap.ext;intro f;funext y
  change normal X * (∑ x,(0:Dual X) x * f (x,y)) = normal X * (∑ x,f (x,y))
  simp

theorem ray_const (X : Type) [AddCommGroup X] [Fintype X] : Ray (fun _ : X => (1:ℂ)) := by
  simpa using quad_ray (0:Dual X) (fun _ : X => (0:X)) (fun _ => 0) (by simp)

theorem PostMap.uniform (s : Bench p) (X : Type) [AddCommGroup X] [Fintype X]
    (e : Elementary p Y) : PostMap s (attach (X:=X) (fun _ : Y => (1:ℂ))) := by
  have t : mass (normal Y • (fun _ : Y => (1:ℂ)))=1 := by
    rw [mass_scale]
    simpa [mass] using normal_sq Y
  refine (Gate.prep s X ((ray_const Y).scale (normal_ne Y)) t e).pick.proportional (normal_ne Y) ?_
  apply LinearMap.ext;intro v;funext ⟨x,y⟩
  change v x*(normal Y*1)=normal Y*(v x*1)
  ring

omit [Fintype X] [AddCommGroup X] [AddCommGroup Y] [Fintype Y] in
theorem read_point (y x : X) (w : Y) : rows y (point (x,w))=point x y • point w := by
  rw [point_pair];rfl

theorem PostMap.indicator (s : Bench p) (e : Elementary p X) (P : X → Prop) :
    PostMap s (diag (fun x => if P x then 1 else 0)) := by
  let a (x : X) : ZMod p := if P x then 0 else 1
  have h := (Gate.pick ((table s e (field_site p) a).eval (field_site p))).seq
    (PostMap.read s 0 X)
  refine h.equal fun x => ?_
  rw [LinearMap.comp_apply,push_point,read_point,diag_point]
  by_cases u : P x <;> simp [a,point,u]

theorem PostMap.phase (s : Bench p) (e : Elementary p X)
    (h : ∀ x,f x=0 ∨ f x^period p=1) : PostMap s (diag f) := by
  let u x := if f x=0 then 1 else f x
  have t : ∀ x,u x^period p=1 := by
    intro x;unfold u;split
    · exact one_pow _
    · exact (h x).resolve_left (by assumption)
  have g := (PostMap.indicator s e (fun x => f x≠0)).seq (phase_table s e u t).pick
  exact g.equal fun x => by by_cases d : f x=0 <;> simp [d,u]

theorem PostMap.sparse (s : Bench p) (e : Elementary p X) (d : Elementary p Y)
    {v : X×Y → ℂ} (h : ∀ x,v x=0 ∨ v x^period p=1) : PostMap s (kernel v) := by
  have u := ((PostMap.uniform s X d).seq (PostMap.phase s (both e d) h)).seq
    (PostMap.erase s X Y)
  have r : ((sumFirst X Y).comp ((diag v).comp
      (attach (fun _ : Y => (1:ℂ)))))=kernel v := by
    apply LinearMap.ext;intro a;funext y
    change (∑ x,v (x,y)*(a x*1))=∑ x,v (x,y)*a x
    simp
  rwa [r] at u

end
end Synthesis
#print axioms Synthesis.PostMap.sparse
#print axioms Synthesis.PostMap.indicator
#print axioms Synthesis.PostMap.erase
