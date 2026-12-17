import SynthReverse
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

def Sends (s : Bench p) (f : X → ℂ) (x : X) :=
  ∃ T : Op X X,Step s T ∧ T f=point x ∧
    ∀ y : X,y≠x → f y=0 → T (point y)=point y

theorem Sends.before {x : X} {T : Op X X} (h : Sends s (T f) x) (b : Step s T)
    (u : ∀ y,f y=0 → T (point y)=point y) : Sends s f x := by
  obtain ⟨A,a,d,v⟩ := h
  refine ⟨_,b.then_do a,d,fun y n k => ?_⟩
  have w : T f y=0 := by
    rw [← first_point y (T f),← u y k,b.iso,first_point,k]
  rw [LinearMap.comp_apply,u y k,v y n w]

def Columns (s : Bench p) (X : Type) [AddCommGroup X] [Fintype X] :=
  ∀ f : X → ℂ,mass f=1 → (∀ i,f i∈ringP p) → ∀ x,Sends s f x

theorem reduce_columns (g : Columns s X) (T : Op X X) (q : Preserves T)
    (m : InRing p (array T)) (u : Finset X) :
    ∃ A : Op X X,Step s A ∧ ∀ x∈u,A (T (point x))=point x := by
  induction u using Finset.induction_on with
  | empty => exact ⟨_,Step.id s X,by simp⟩
  | @insert x u n ih =>
    obtain ⟨A,a,h⟩ := ih
    let f := A (T (point x))
    have k : mass f=1 := (a.mass _).trans ((q.mass _).trans (mass_point _))
    have e : ∀ i,f i∈ringP p := a.scale (f:=T (point x)) (fun i => m i x)
    obtain ⟨B,b,l,t⟩ := g f k e x
    refine ⟨_,a.then_do b,fun y v => ?_⟩
    rcases mem_insert.mp v with rfl|r
    · exact l
    have d : y≠x := fun e => n (e ▸ r)
    have z : f y=0 := by
      unfold f
      rw [← first_point y (A (T (point x))),← h y r,a.iso,q,first_point,point,if_neg d]
    rw [LinearMap.comp_apply,h _ r,t _ d z]

theorem solve_square [DecidableEq X] (g : Columns s X) (V : Matrix X X ℂ)
    (r : InRing p V) (q : Vᴴ*V=1) : Gate s (linear V) := by
  obtain ⟨A,a,h⟩ := reduce_columns g _ ((gram_iff _).mp q)
    (by rw [array_linear];exact r) univ
  exact a.back.on_points fun x => (congrArg (adj A) (h x (mem_univ x))).symm.trans
    (a.iso.adjoint _)

theorem small (s : Bench p) (g : ∀ n,Columns s (Register p n)) : Implements s := by
  intro X Y _ _ _ _ _ V e d v q
  obtain ⟨n,W,i,j,_,h,k,_,r⟩ := square_extension v q
  exact (solve_square (g n) W h k).compress e d (reg _ _) i.injective j.injective r

end
end Synthesis
#print axioms Synthesis.reduce_columns
#print axioms Synthesis.small
