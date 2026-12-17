import SynthSmallEntries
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

local notation "χ" => ZMod.stdAddChar

theorem row_sum (j : ZMod p) :
    ∑ k,χ (-(j*k))=if j=0 then (p:ℂ) else 0 := by
  simp only [← neg_mul]
  change (∑ k,frequency p (-j) k)=_
  rw [AddChar.sum_eq_ite,ZMod.card]
  simp

theorem square_zero_three : butterfly 3 (butterfly 3 (point 0))= -(point 0) := by
  funext j
  rw [b_sum (Or.inr rfl)]
  simp only [three_entry,mul_zero,neg_zero,AddChar.map_zero_eq_one,mul_one,← sum_mul,row_sum,
    Pi.neg_apply,point]
  split
  · rw [beta,if_neg (by decide : 3≠2)];push_cast
    linear_combination (4/3:ℂ)*ternary_relation
  · ring

theorem control_sign (s : Bench 3) (e : Elementary 3 X) (P : X → Prop) :
    Gate s (diag (fun x => if P x then (-1:ℂ) else 1)) := by
  have g : Gate s (control P (butterfly 3)) :=
    control_mixing s (field_site 3) e P _ digit_period
  have v : Move s (fun x : X => ((0:ZMod 3),x)) :=
    ((Move.store s X (field_site 3)).seq (Move.swap s X (ZMod 3))).replace fun _ => rfl
  have a := (Gate.seq v g).seq g
  refine a.clear (z:=0) fun x => ?_
  funext ⟨i,y⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,push_point,diag_point]
  change column (control P _ (control P _ (point ((0:ZMod 3),x)))) y i=
    point 0 i*((if P x then (-1:ℂ) else 1)*point x y)
  have b : column (point ((0:ZMod 3),x)) y=point x y • point 0 := by
    rw [point_pair];exact funext fun _ => mul_comm _ _
  rw [control_column,control_column,b]
  by_cases t : y=x
  · subst y
    by_cases k : P x <;> simp [k,square_zero_three,point]
  by_cases k : P y <;> simp [k,point,t]

theorem signs (s : Bench p) (e : Elementary p X) (a : SmallPrime p) (P : X → Prop) :
    Gate s (diag (fun x => if P x then (-1:ℂ) else 1)) := by
  rcases a with rfl|rfl
  · apply phase_table s e;intro x
    split
    · change (-1:ℂ)^4=1;norm_num
    · exact one_pow _
  exact control_sign s e P

def Signed (p : ℕ) (z : ℂ) := z^period p=1 ∨ (-z)^period p=1

theorem Signed.norm (h : Signed p z) : ‖z‖=1 := by
  rcases h with e|e
  · exact root_modulus e
  simpa using root_modulus e

theorem Signed.mem (h : Signed p z) : z∈ringP p := by
  rcases h with e|e
  · exact in_ring e
  simpa using (ringP p).neg_mem (in_ring e)

omit [Fact p.Prime] in
theorem Signed.star (h : Signed p z) : Signed p (conj z) := by
  rcases h with e|e
  · left;rw [← map_pow,e,map_one]
  right;rw [← map_neg,← map_pow,e,map_one]

omit [Fact p.Prime] in
theorem Signed.one (p : ℕ) : Signed p 1 := Or.inl (one_pow _)

theorem signed_phase (s : Bench p) (e : Elementary p X) (a : SmallPrime p)
    (d : ∀ x,Signed p (f x)) : Gate s (diag f) := by
  let P (x : X) := f x^period p≠1
  let v (x : X) := if P x then -f x else f x
  have t (x : X) : v x^period p=1 := by
    unfold v;split
    · exact (d x).resolve_left (by assumption)
    · exact not_ne_iff.mp (by assumption)
  have g := (signs s e a P).times (phase_table s e v t)
  have r : (fun x => (@ite ℂ (P x) (Classical.propDecidable _) (-1) 1)*v x)=f := by
    funext x;by_cases u : P x <;> simp [v,u]
  rw [← r];exact g

theorem phase_step (s : Bench p) (e : Elementary p X) (a : SmallPrime p)
    (d : ∀ x,Signed p (f x)) : Step s (diag f) := by
  refine ⟨diag_gram (fun x => (d x).norm),?_,?_⟩
  · intro i j;change f i*point j i∈_
    exact (ringP p).mul_mem (d i).mem (by unfold point;split <;> simp)
  rw [adj_diag];exact signed_phase s e a fun i => (d i).star

end
end Synthesis
#print axioms Synthesis.square_zero_three
#print axioms Synthesis.phase_step
