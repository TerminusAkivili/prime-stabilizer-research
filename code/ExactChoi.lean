import ExactRadical
import ExactReference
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
open Matrix
open Weyl (Register)
variable {C : Type} [AddCommGroup C] [Fintype C] {c : C → ℂ} {U : Matrix Y X ℂ}

open Deterministic (density)
open Catalytic (choi choi_entries withEnvironment choi_unit)

def choiState {X Y : Type} [Fintype X] (U : Matrix Y X ℂ) :=
  choi U (surd (Fintype.card X))

omit [AddCommGroup Y] in
theorem choi_normalized [DecidableEq X] (h : Uᴴ*U=1) : mass (choiState U)=1 :=
  unit_iff.mp (choi_unit U h _ (surd_conj _) (surd_ne Fintype.card_pos) (surd_sq _))

theorem choi_free (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X] :
    Ray (choiState (1:Matrix X X ℂ)) := by
  have q : choiState (1:Matrix X X ℂ)=(surd (Fintype.card X))⁻¹ • bell X := by
    funext ⟨i,j⟩
    simp only [choiState,choi,Matrix.one_apply,bell,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
    rw [mul_comm];split_ifs <;> rfl
  rw [q]
  exact (ray_bell _).scale (inv_ne_zero (surd_ne Fintype.card_pos))

omit [AddCommGroup X] [AddCommGroup Y] [Fintype Y] in
theorem choi_action [DecidableEq X] (U : Matrix Y X ℂ) :
    extendOp (linear U) (choiState (1:Matrix X X ℂ))=choiState U := by
  funext ⟨i,j⟩
  have v : column (choiState (1:Matrix X X ℂ)) j=(surd (Fintype.card X))⁻¹ • point j := by
    funext x
    simp only [choiState,column,choi,Matrix.one_apply,point,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
    rw [mul_comm];split_ifs <;> rfl
  change linear U (column _ j) i=U i j / _
  rw [v,map_smul,Pi.smul_apply,smul_eq_mul,linear_point,div_eq_mul_inv,mul_comm]

theorem choi_necessary [DecidableEq X] (a : Elementary p X) (b : Elementary p C)
    (h : Uᴴ*U=1) (m : mass c=1) (t : Channel p c (linear U)) :
    Admissible p (density (choiState U)) := by
  have k := (t.catalyzes m ((gram_iff _).mp h)).spectator X
  have f := k.on_ray (both a a) (choi_free X)
    (choi_normalized (by rw [conjTranspose_one,Matrix.one_mul]))
  rw [choi_action] at f
  exact f.admissible b (unit_ne m) (choi_normalized h)

theorem choi_sufficient [DecidableEq X] (a : Elementary p X) (b : Elementary p Y)
    (m : Implements (cubes p)) (h : Uᴴ*U=1) (d : Admissible p (density (choiState U))) :
    ∃ (n : ℕ) (c : Register p n → ℂ),mass c=1 ∧ Channel p c (linear U) := by
  have e : Admissible p
      (fun u : (Y×(Y×X))×X => withEnvironment U (choiState U) u.1 u.2) :=
    (d.surd_mul (Fintype.card X)).pull (fun u => ((u.1.1,u.2),u.1.2))
      (fun _ => choi_entries U _ (surd_ne Fintype.card_pos) _ _ _ _)
  obtain ⟨n,c,g,q⟩ := with_discard a b (both b a) m h _ (choi_normalized h) e
  exact ⟨n,c,g,q.channel g ((gram_iff _).mp h)⟩

theorem deterministic_channel [DecidableEq X] (a : Elementary p X) (b : Elementary p Y)
    (d : Deaconu p) (h : Uᴴ*U=1) :
    (∃ (n : ℕ) (c : Register p n → ℂ),mass c=1 ∧ Channel p c (linear U)) ↔
      Admissible p (density (choiState U)) := by
  refine ⟨?_,choi_sufficient a b (synthesis _ d) h⟩
  rintro ⟨n,c,m,t⟩
  exact choi_necessary a (reg p n) h m t

end
end Synthesis
#print axioms Synthesis.choi_necessary
#print axioms Synthesis.choi_sufficient
#print axioms Synthesis.deterministic_channel
