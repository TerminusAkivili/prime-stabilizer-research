import PlanarGroups
import PlanarErrors
open Finset Real RankTransfer
open scoped Classical BigOperators
namespace Planar
noncomputable section

structure Design (F I R : Type) [Field F] (h m : ℕ) (u : F → Equiv.Perm (Pair F)) where
  g : Groups (Controls F h) I R
  S : Code F h m → I → Finset (Fin m)
  tile : Code F h m → I → Fin m → Equiv.Perm (Pair F)
  same : ∀ c q i, i ∈ S c (g.key q) →
    (u (eval (c i) q.2)).symm.trans (u (eval (c i) q.1)) = tile c (g.key q) i

namespace Design
variable {F I R Z K E J : Type} [Field F] [DecidableEq F] [Fintype F]
    [Fintype K] [Fintype E] [DecidableEq K] [Zero E] [Fintype Z] [Fintype J]
    {h m b : ℕ} {u : F → Equiv.Perm (Pair F)}
    {s : Schedule K E} {U : Gate K E F Z} (D : Design F I R h m u)

def marks (c : Code F h m) (q : Pair (Controls F h)) := D.S c (D.g.key q)

def byDiff (F : Type) [Field F] [DecidableEq F] [Fintype F] (h m : ℕ) :
    Design F (Controls F h) (Controls F h) h m shearMap where
  g := differences _
  S := shears
  tile c k i := shearMap (FlatAnchor.dot (c i).1 k)
  same c q i _ := by rw [shear_difference,eval_diff]; rfl

def byOrder (d : F) (h m : ℕ) :
    Design F (Pair (Controls F h)) Unit h m (change d) where
  g := ordered _
  S c q := pairs d c q.1 q.2
  tile _ _ _ := Equiv.prodComm _ _
  same _ _ _ hi := changes (mem_filter.mp hi).2

abbrev Draw (F K Z J : Type) (m b h : ℕ) :=
  Record K (Code F h m) (Fin m → Z) J m b

def chunk (s : Schedule K E) (U : Gate K E F Z)
    (T : Phases (Word K E m b) J 0) (y : Word K E m b → ℂ)
    (j : Draw F K Z J m b h) (k : I) :=
  D.g.portion T j.2.2.2 y (run (program s U) j.1 j.2.1.1 j.2.2.1.1)
    (run (program s U) j.1 j.2.1.2 j.2.2.1.2) k

def zone (s : Schedule K E) (j : Draw F K Z J m b h) (l : ℝ) (k : I) :=
  univ.filter (fun e : Pair (Word K E m b) =>
    s.trim l (D.S j.1 k) (e.1 ∘ j.2.1.1) (e.2 ∘ j.2.1.2))

omit [DecidableEq F] [Fintype Z] in
theorem regroup (s : Schedule K E) (U : Gate K E F Z)
    (T : Phases (Word K E m b) J 0) (y : Word K E m b → ℂ)
    (j : Draw F K Z J m b h) (l : ℝ) :
    remove s (program s U) T y l D.marks j =
    ∑ k ∈ D.g.keys, ∑ e ∈ D.zone s j l k, D.chunk s U T y j k e := by
  exact D.g.assemble T j.2.2.2 y (run (program s U) j.1 j.2.1.1 j.2.2.1.1)
    (run (program s U) j.1 j.2.1.2 j.2.2.1.2)
      (fun k e => s.trim l (D.S j.1 k) (e.1 ∘ j.2.1.1) (e.2 ∘ j.2.1.2))

omit [Fintype E] [DecidableEq K] [DecidableEq F] in
theorem shared (v : Valid s U u)
    (T : Phases (Word K E m b) J 0) (y : Word K E m b → ℂ)
    (j : Draw F K Z J m b h) (k : I) (e : Pair (Word K E m b))
    (M : Finset (Fin m))
    (hm : s.scars (D.S j.1 k) (e.1 ∘ j.2.1.1) ∪
      s.scars (D.S j.1 k) (e.2 ∘ j.2.1.2) ⊆ M) :
    Shared (D.g.legs k) (D.S j.1 k \ M) (fun i => permK (D.tile j.1 k i))
      (D.chunk s U T y j k e) := by
  let a := j.2.2.1
  let w := e.1 ∘ j.2.1.1
  let w' := e.2 ∘ j.2.1.2
  apply common
  · intro q x z hne
    by_cases h : D.g.key q=k
    · subst k
      exact D.g.allows q
    · simp [chunk,Groups.portion,h] at hne
  intro q
  by_cases h : D.g.key q=k
  · subst k
    refine ⟨T.paired.ch j.2.2.2 e * (pairW y e *
      ((s.acceptAll w:ℂ)*s.acceptAll w')),segment U j.1 a w w' q,?_,?_⟩
    · intro i hi
      obtain ⟨hi',hn⟩ := mem_sdiff.mp hi
      rw [← D.same _ q i hi']
      exact v.off_mark j.1 q a w w' _ i hi' (fun x => hn (hm x))
    · intro x z
      simp only [chunk,Groups.portion,if_true,term,run]
      rw [segment_prod s U j.1 a w w' q x z]
      simp only [mul_assoc]
  · refine ⟨0,fun i => permK (D.tile j.1 k i),fun i _ => ⟨1,by simp⟩,?_⟩
    intro x z
    simp [chunk,Groups.portion,h]

end Design
end
end Planar
#print axioms Planar.Design.shared

