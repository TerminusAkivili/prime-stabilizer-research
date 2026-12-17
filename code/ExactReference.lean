import ExactState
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

/-- The reference index is untouched. The catalyst accompanies the data
in every reference column. -/
def observed {X Y C R : Type} (D : Op (X×C) (Y×C)) (c : C → ℂ)
    (x : X×R → ℂ) (t : (Y×R)×C) :=
  D (pair (column x t.1.2) c) (t.1.1,t.2)

/-- Equality of the unconditioned channel on all rank-one operators,
including off-diagonal matrix units, with any finite reference. -/
def Channel (p : ℕ) [Fact p.Prime] (c : C → ℂ) (A : Op X Y) :=
  ∃ (r : ℕ) (I : Type) (_ : Fintype I) (F : (cubes p).Θ → I → Op (X×C) (Y×C)),
    Allot (cubes p) r F ∧
    ∀ (R : Type) [Fintype R] (f g : X×R → ℂ) (a b : (Y×R)×C),
      ∑ i,observed (F () i) c f a*conj (observed (F () i) c g b)=
        pair (extendOp A f) c a*conj (pair (extendOp A g) c b)

theorem Catalyzes.channel (h : Catalyzes p c A) (n : mass c=1) (v : Preserves A) :
    Channel p c A := by
  obtain ⟨r,I,i,F,q,u⟩ := h
  choose z k using u
  have b : mass (pair (point (0:X)) c)=1 := by rw [mass_pair,n,mass_point,one_mul]
  have d : mass (pair (A (point 0)) c)=1 := by rw [mass_pair,n,v.mass,mass_point,one_mul]
  have a := total_scalars (q.raw.net.balanced ()) b d (fun i => k i (point 0))
  refine ⟨r,I,i,F,q,fun R _ f g x y => ?_⟩
  simp only [observed,k,Pi.smul_apply,smul_eq_mul,unit_sums a]
  rfl

theorem Channel.catalyzes (h : Channel p c A) (n : mass c=1) (v : Preserves A) :
    Catalyzes p c A := by
  obtain ⟨r,I,i,F,q,u⟩ := h
  have m : extendOp A (bell X)≠0 := by
    have g : A (point 0)≠0 := unit_ne ((v.mass _).trans (mass_point _))
    exact fun e => g (funext fun y => congrFun e (y,0))
  have b : PureMarginal (fun j => observed (F () j) c (bell X)) (pair (extendOp A (bell X)) c) :=
    ⟨1,fun x y => by rw [one_mul];exact u X (bell X) (bell X) x y⟩
  refine ⟨r,I,i,F,q,fun j => ?_⟩
  obtain ⟨z,k⟩ := b.refine (pair_ne m (unit_ne n)) j
  have t : (F () j).comp (attach c)=z • (attach c).comp A := by
    apply basis_ext
    intro x
    funext ⟨y,s⟩
    exact congrFun k ((y,x),s)
  exact ⟨z,fun f => LinearMap.congr_fun t f⟩

theorem channel_iff (n : mass c=1) (v : Preserves A) :
    Channel p c A ↔ Catalyzes p c A :=
  ⟨fun h => h.catalyzes n v,fun h => h.channel n v⟩

end
end Synthesis
#print axioms Synthesis.channel_iff
