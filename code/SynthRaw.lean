import SynthFull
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

/-- Primitive finite instruments. Only copies of the source, free gates
and classical control occur. In particular there is no reserve rule. -/
inductive Raw {p : ℕ} [Fact p.Prime] (s : Bench p) : {X Y J : Type} →
    [AddCommGroup X] → [AddCommGroup Y] → [Fintype X] → [Fintype Y] → [Fintype J] →
    (s.Θ → J → Op X Y) → Prop
  | free {X Y J : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] [Fintype J]
      {G : J → Op X Y} (h : Schedule p G) : Raw s (fun _ => G)
  | load {X : Type} [AddCommGroup X] [Fintype X] (n : ℕ) :
      Raw s (fun t (_ : Unit) => attach (X:=X) (copies n (s.state t)))
  | side {X Y J Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
      [Fintype X] [Fintype Y] [Fintype J] [Fintype Z] {F : s.Θ → J → Op X Y}
      (h : Raw s F) : Raw s (fun t j => extendOp (Z:=Z) (F t j))
  | adapt {X Y Z J : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
      [Fintype X] [Fintype Y] [Fintype Z] [Fintype J] {F : s.Θ → J → Op X Y}
      {M : J → Type} [∀ j,Fintype (M j)] {G : ∀ j,s.Θ → M j → Op Y Z}
      (h : Raw s F) (k : ∀ j,Raw s (G j)) :
      Raw s (fun t (i : Σ j,M j) => (G i.1 t i.2).comp (F t i.1))
  | rename {X Y I J : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
      [Fintype I] [Fintype J] {F : s.Θ → I → Op X Y} (h : Raw s F) (b : J ≃ I) :
      Raw s (fun t j => F t (b j))

variable {s : Bench p} {I J : Type} [Fintype I] [Fintype J]
    {F : s.Θ → I → Op X Y} {G : s.Θ → J → Op Y Z}

theorem Raw.seq (h : Raw s F) (k : Raw s G) :
    Raw s (fun t (i : I×J) => (G t i.2).comp (F t i.1)) :=
  (h.adapt (M:=fun _ => J) (G:=fun _ => G) (fun _ => k)).rename (Equiv.sigmaEquivProd I J).symm


theorem Raw.net (h : Raw s F) : Net s F := by
  induction h with
  | free t => exact .free t
  | load n => exact .load n
  | side _ a => exact .side a
  | adapt _ _ a b => exact .adapt a b
  | rename _ e a => exact .rename a e

def Direct (s : Bench p) (A : Op X Y) := Raw s (fun _ (_ : Unit) => A)

theorem Direct.wire (s : Bench p) (a : X ≃+ Y) : Direct s (push a) := by
  have e : (Clifford.rename a).map.toLinearMap=push a := by
    apply push_map;intro x;funext y
    change point x (a.symm y)=point (a x) y
    simp [point,a.symm_apply_eq]
  rw [← e]
  exact .free (.turn _)

theorem Raw.after (h : Raw s F) (k : Direct s B) :
    Raw s (fun t i => B.comp (F t i)) :=
  (h.seq k).rename (Equiv.prodUnique I Unit).symm

theorem Raw.before (h : Raw s G) (k : Direct s A) :
    Raw s (fun t j => (G t j).comp A) :=
  (Raw.seq k h).rename (Equiv.uniqueProd J Unit).symm

theorem Direct.seq (h : Direct s A) (k : Direct s B) : Direct s (B.comp A) :=
  Raw.after h k

theorem Raw.rewrite (h : Raw s F) {G : s.Θ → I → Op X Y}
    (w : ∀ t i x,F t i (point x)=G t i (point x)) : Raw s G := by
  have q : F=G := funext fun t => funext fun i => basis_ext (w t i)
  rwa [← q]

theorem raw_cubes {I : Type} [Fintype I] {F : (cubes p).Θ → I → Op X Y}
    (h : Net (cubes p) F) : Raw (cubes p) F := by
  induction h with
  | free t => exact .free t
  | load n => exact .load n
  | @reserve X _ _ =>
    let e := (AddEquiv.refl X).prodCongr (singleSite (Triple p))
    have t := (Raw.load (s:=cubes p) (X:=X) 1).after (Direct.wire _ e)
    refine t.rewrite fun _ _ x => ?_
    have g : push e=(Clifford.rename e).map.toLinearMap := by
      symm;apply push_map;intro j;funext y
      change point j (e.symm y)=point (e j) y
      simp [point,e.symm_apply_eq]
    rw [g]
    funext ⟨i,y⟩
    change point x i*(∏ _k : Fin 1,cubicUnit p y)=point x i*cubicUnit p y
    simp
  | side _ a => exact .side a
  | adapt _ _ a b => exact .adapt a b
  | rename _ e a => exact .rename a e

end
end Synthesis
#print axioms Synthesis.Raw.net
#print axioms Synthesis.raw_cubes
