import SynthReturn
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

/-- All records implement the same linear map up to a scalar independent
of the data. This includes every spectator by linearity. -/
def Gate (s : Bench p) (A : Op X Y) :=
  ∃ (I : Type) (_ : Fintype I) (F : s.Θ → I → Op X Y),Net s F ∧
    ∀ θ i,∃ z : ℂ,F θ i=z • A

theorem Gate.single (h : Net s (fun _ (_ : Unit) => A)) : Gate s A :=
  ⟨Unit,inferInstance,_,h,fun _ _ => ⟨1,(one_smul _ _).symm⟩⟩

theorem turn (s : Bench p) (T : Clifford X Y) : Gate s T.map.toLinearMap :=
  Gate.single (.free (.turn T))

theorem identity (s : Bench p) (X : Type) [AddCommGroup X] [Fintype X] :
    Gate s (LinearMap.id : Op X X) := turn s (Clifford.idGate X)

theorem Gate.seq (a : Gate s A) (b : Gate s B) : Gate s (B.comp A) := by
  obtain ⟨I,i,F,h,u⟩ := a
  obtain ⟨J,j,G,k,v⟩ := b
  refine ⟨I×J,inferInstance,_,h.seq k,fun θ ⟨l,r⟩ => ?_⟩
  obtain ⟨a,e⟩ := u θ l
  obtain ⟨b,d⟩ := v θ r
  exact ⟨a*b,by simp [e,d,LinearMap.smul_comp,LinearMap.comp_smul,smul_smul]⟩

theorem Gate.side (h : Gate s A) (Z : Type) [AddCommGroup Z] [Fintype Z] :
    Gate s (extendOp (Z:=Z) A) := by
  obtain ⟨I,i,F,h,u⟩ := h
  refine ⟨I,i,_,h.side,fun θ j => ?_⟩
  obtain ⟨a,e⟩ := u θ j
  exact ⟨a,by rw [e];rfl⟩

omit [AddCommGroup X] [AddCommGroup Y] [Fintype Y] in
theorem basis_ext {A B : Op X Y} (h : ∀ x,A (point x)=B (point x)) : A=B := by
  have d : matrix A=matrix B := funext fun x => congrFun (h _) _
  rw [← matrix_op A,d,matrix_op]

theorem Gate.on_points (h : Gate s A) {D : Op X Y}
    (e : ∀ x,A (point x)=D (point x)) : Gate s D := basis_ext e ▸ h

theorem Gate.adapt (h : Net s F) {T : I → Op Y Z} (b : ∀ i,Gate s (T i))
    {D : Op X Z} (e : ∀ θ i,∃ z : ℂ,(T i).comp (F θ i)=z • D) : Gate s D := by
  choose J j G k v using b
  letI := j
  refine ⟨Σ i,J i,inferInstance,_,h.adapt k,fun θ ⟨i,l⟩ => ?_⟩
  obtain ⟨a,g⟩ := v i θ l
  obtain ⟨b,t⟩ := e θ i
  exact ⟨a*b,by simp only [g,LinearMap.smul_comp,t,smul_smul]⟩

theorem Gate.feed {y : Y → ℂ} (h : Net s (fun _ (_:Unit) => attach (X:=X) y)) :
    Gate s (attach (X:=X) y) := Gate.single h

theorem Gate.prep (s : Bench p) (X : Type) [AddCommGroup X] [Fintype X]
    {y : Y → ℂ} (r : Ray y) (t : mass y=1) (e : Elementary p Y) :
    Gate s (attach (X:=X) y) := .single (.free (.prep _ r t e))

omit [AddCommGroup X] in
theorem mass_point (x : X) : mass (point x)=1 := by
  simp [mass,point,apply_ite (fun z : ℂ => ‖z‖),ite_pow]

theorem Gate.zero (s : Bench p) (X : Type) [AddCommGroup X] [Fintype X] (e : Elementary p Y) :
    Gate s (attach (X:=X) (point (0:Y))) := .prep s X (ray_point 0) (mass_point _) e

theorem Gate.clear {C : Op X (Z×Y)} (h : Gate s C) {z : Z}
    (e : ∀ x,C (point x)=pair (point z) (A (point x))) : Gate s A := by
  obtain ⟨I,i,F,h,v⟩ := h
  refine ⟨I×Z,inferInstance,_,h.seq (.free .read),fun θ ⟨j,w⟩ => ?_⟩
  obtain ⟨a,d⟩ := v θ j
  refine ⟨a*point z w,basis_ext fun x => ?_⟩
  simp only [d,LinearMap.comp_apply,LinearMap.smul_apply,map_smul,e,mul_smul]
  rfl

end
end Synthesis
#print axioms Synthesis.Gate.seq
#print axioms Synthesis.Gate.side
#print axioms Synthesis.Gate.adapt
#print axioms Synthesis.Gate.clear
