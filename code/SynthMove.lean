import SynthGate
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

variable {a : X → Y} {b : Y → Z}

def push {X Y : Type} [Fintype X] (a : X → Y) : Op X Y :=
  kernel (fun t => point (a t.1) t.2)

omit [AddCommGroup X] [AddCommGroup Y] [Fintype Y] in
@[simp] theorem push_point (a : X → Y) (x : X) : push a (point x)=point (a x) :=
  funext fun y => congrFun (op_matrix (fun t : X×Y => point (a t.1) t.2)) (x,y)

omit [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] in
theorem point_pair (x : X) (y : Y) : point (x,y) = pair (point x) (point y) := by
  funext ⟨i,j⟩
  by_cases h : i=x <;> simp [point,pair,h]

omit [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Fintype X] [Fintype Y] [Fintype Z] in
theorem extend_pair (A : Op X Y) (v : X → ℂ) (w : Z → ℂ) :
    extendOp (Z:=Z) A (pair v w)=pair (A v) w := by
  funext ⟨y,z⟩
  have u : column (pair v w) z=w z • v := funext fun x => mul_comm _ _
  change A (column (pair v w) z) y=A v y*w z
  rw [u,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

omit [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] in
@[simp] theorem attach_pair (x : X) (y : Y) :
    attach (point y) (point x)=point (x,y) := (point_pair _ _).symm

omit [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Fintype X] [Fintype Y] [Fintype Z] in
theorem extend_point (A : Op X Y) (x : X) (z : Z) :
    extendOp A (point (x,z))=pair (A (point x)) (point z) := by rw [point_pair,extend_pair]

def Move (s : Bench p) (a : X → Y) := Gate s (push a)

theorem Move.of_gate (h : Gate s A) (g : ∀ x,A (point x)=point (a x)) : Move s a :=
  h.on_points fun x => (g x).trans (push_point a x).symm

theorem Move.seq (h : Move s a) (g : Move s b) : Move s (fun x => b (a x)) :=
  .of_gate (Gate.seq h g) fun x => by simp

theorem Move.side (h : Move s a) (Z : Type) [AddCommGroup Z] [Fintype Z] :
    Move s (fun x : X×Z => (a x.1,x.2)) :=
  .of_gate (Gate.side h Z) fun ⟨x,z⟩ => by rw [extend_point,push_point,← point_pair]

theorem Move.linear (s : Bench p) (e : X ≃+ Y) : Move s (fun x => e x) := by
  refine .of_gate (turn s (Clifford.rename e)) (fun x => ?_)
  funext y
  change point x (e.symm y)=point (e x) y
  simp [point,e.symm_apply_eq]

theorem Move.translate (s : Bench p) (d : X) : Move s (fun x => x+d) := by
  refine .of_gate (turn s (Clifford.pulse (-d,(0:Dual X)))) (fun x => ?_)
  funext y
  change (0:Dual X) y * point x (y+-d) = point (x+d) y
  simp [point,← sub_eq_add_neg,sub_eq_iff_eq_add]

theorem Move.replace (h : Move s a) {a' : X → Y} (e : ∀ x,a x=a' x) : Move s a' :=
  funext e ▸ h

theorem Move.swap (s : Bench p) (X Y : Type) [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] : Move s (@Prod.swap X Y) :=
  (Move.linear s (AddEquiv.prodComm : X×Y ≃+ Y×X)).replace (fun _ => rfl)

theorem Move.right (h : Move s a) (Z : Type) [AddCommGroup Z] [Fintype Z] :
    Move s (fun x : Z×X => (x.1,a x.2)) :=
  (((Move.swap s Z X).seq (h.side Z)).seq (Move.swap s Y Z)).replace (fun _ => rfl)

theorem Move.store (s : Bench p) (X : Type) [AddCommGroup X] [Fintype X] (e : Elementary p Y) :
    Move s (fun x : X => (x,(0:Y))) :=
  .of_gate (.zero s X e) fun _ => attach_pair _ _

theorem Move.clear {v : X → Y×Z} (h : Move s v) (e : ∀ x,v x=(a x,0)) :
    Move s a := by
  refine Gate.clear (z:=0) (Gate.seq h (Move.swap s Y Z)) (fun x => ?_)
  rw [LinearMap.comp_apply,push_point,e,push_point,push_point,Prod.swap_prod_mk,point_pair]

end
end Synthesis
#print axioms Synthesis.Move.linear
#print axioms Synthesis.Move.translate
#print axioms Synthesis.Move.clear
#print axioms Synthesis.extend_pair
