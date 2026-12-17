import SynthBench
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

/-- Finite adaptive instruments. All choices of gates, record indices and
acceptance criteria are independent of the source parameter. Resources are
drawn from disjoint blocks. A reserve request uses an already prepared
cubic state. -/
inductive Net {p : ℕ} [Fact p.Prime] (s : Bench p) : {X Y J : Type} →
    [AddCommGroup X] → [AddCommGroup Y] → [Fintype X] → [Fintype Y] → [Fintype J] →
    (s.Θ → J → Op X Y) → Prop
  | free {X Y J : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] [Fintype J]
      {G : J → Op X Y} (h : Schedule p G) : Net s (fun _ => G)
  | load {X : Type} [AddCommGroup X] [Fintype X] (n : ℕ) :
      Net s (fun t (_ : Unit) => attach (X:=X) (copies n (s.state t)))
  | reserve {X : Type} [AddCommGroup X] [Fintype X] :
      Net s (fun _ (_ : Unit) => attach (X:=X) (cubicUnit p))
  | side {X Y J Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
      [Fintype X] [Fintype Y] [Fintype J] [Fintype Z] {F : s.Θ → J → Op X Y}
      (h : Net s F) : Net s (fun t j => extendOp (Z:=Z) (F t j))
  | adapt {X Y Z J : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
      [Fintype X] [Fintype Y] [Fintype Z] [Fintype J] {F : s.Θ → J → Op X Y}
      {M : J → Type} [∀ j,Fintype (M j)] {G : ∀ j,s.Θ → M j → Op Y Z}
      (h : Net s F) (k : ∀ j,Net s (G j)) :
      Net s (fun t (i : Σ j,M j) => (G i.1 t i.2).comp (F t i.1))
  | rename {X Y I J : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
      [Fintype I] [Fintype J] {F : s.Θ → I → Op X Y} (h : Net s F) (b : J ≃ I) :
      Net s (fun t j => F t (b j))

variable {s : Bench p} {I J : Type} [Fintype I] [Fintype J]
    {F : s.Θ → I → Op X Y} {G : s.Θ → J → Op Y Z}

theorem Net.seq (h : Net s F) (k : Net s G) :
    Net s (fun t (i : I×J) => (G t i.2).comp (F t i.1)) :=
  (h.adapt (M:=fun _ => J) (G:=fun _ => G) (fun _ => k)).rename (Equiv.sigmaEquivProd I J).symm

omit [AddCommGroup X] [AddCommGroup Y] in
theorem load_total (v : Y → ℂ) (h : mass v=1) :
    Balanced (V:=fun _ : Unit => X×Y) (fun _ => attach (X:=X) v) := by
  intro f g;rw [Fintype.sum_unique]
  exact (bracket_pair f g v v).trans (by rw [bracket_self,h,Complex.ofReal_one,mul_one])

set_option maxHeartbeats 600000 in
theorem Net.balanced (h : Net s F) (t : s.Θ) : Balanced (V:=fun _ => Y) (F t) := by
  induction h with
  | free u => exact u.regular.balanced
  | load n => exact load_total _ (by rw [mass_copies,s.unit,one_pow])
  | reserve => exact load_total _ (unit_cubic p)
  | side _ ih => exact ih.spectator
  | @adapt X Y Z J _ _ _ _ _ _ _ F M _ G _ _ ih ik =>
    intro f g
    rw [Fintype.sum_sigma]
    exact (sum_congr rfl fun i _ => ik i (F t i f) (F t i g)).trans (ih f g)
  | @rename X Y I J _ _ _ _ _ _ F _ b ih =>
    exact fun f g => (b.sum_comp (fun i => bracket (F t i f) (F t i g))).trans (ih _ _)

end
end Synthesis
#print axioms Synthesis.Net.seq
#print axioms Synthesis.Net.balanced
