import AbelExec
import AbelCan
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
open Real Postselect
variable {d n k p : ℕ} {γ a b : ℝ} {J : Type} [Fintype J]
    {V : J → Type} [∀ j,AddCommGroup (V j)] [∀ j,Fintype (V j)]

/-- The record retains only a known product of cubic states, up to
the overall amplitude and reversible indexing. Unit is a scalar wire. -/
inductive CubicOut (d : ℕ) : {X : Type} → [AddCommGroup X] → [Fintype X] →
    (X → ℂ) → ℕ → Prop
  | scalar (a : Unit → ℂ) : CubicOut d a 0
  | dead {X : Type} [AddCommGroup X] [Fintype X] : CubicOut d (0 : X → ℂ) 0
  | cube (p : ℕ) [Fact p.Prime] (h : p ∣ d) : CubicOut d (Planar.cubicUnit p) 1
  | scale {X : Type} [AddCommGroup X] [Fintype X] {v : X → ℂ} {n : ℕ}
      (o : CubicOut d v n) (c : ℂ) : CubicOut d (c • v) n
  | tensor {X Y : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
      {v : X → ℂ} {u : Y → ℂ} {m n : ℕ} (o : CubicOut d v m) (s : CubicOut d u n) :
      CubicOut d (pair v u) (m+n)
  | pull {X Y : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
      {v : X → ℂ} {u : Y → ℂ} {n : ℕ} (o : CubicOut d v n)
      (e : Y ≃+ X) (h : ∀ y,u y=v (e y)) : CubicOut d u n

def reward (γ : ℝ) {X : Type} [Fintype X] (v : X → ℂ) (n : ℕ) :=
  mass v * exp (-(n:ℝ)*γ)

theorem CubicOut.valid (h : CubicOut d f n) (γ : ℝ) :
    Can d γ f n (reward γ f n) := by
  induction h with
  | scalar a => simpa [reward] using (Can.discard (d:=d) (γ:=γ) a 0)
  | dead => simpa [reward] using (Can.discard (d:=d) (γ:=γ) _ 0)
  | cube p h => simpa [reward,Planar.unit_cubic] using (Can.unit (γ:=γ) p h)
  | scale o c ih =>
    rw [reward,mass_scale,mul_assoc];exact ih.scale c
  | tensor o s ih ik =>
    rw [reward,mass_pair,Nat.cast_add,neg_add,add_mul,exp_add,mul_mul_mul_comm]
    exact ih.tensor ik
  | pull o e h ih =>
    rw [reward,← Fidelity.mass_move e.toEquiv (fun x => (h x).symm)]
    exact ih.pull e h

/-- A physical realization lists an executable complete instrument
on the input. Only the stated input is subject to the output promise. -/
structure Protocol (d : ℕ) (γ : ℝ) (f : X → ℂ) (n : ℕ) (a : ℝ) where
  I : Type
  [fin : Fintype I]
  W : I → Type
  [grp : ∀ i,AddCommGroup (W i)]
  [size : ∀ i,Fintype (W i)]
  D : Channel X I W
  M : I → ℕ
  cap : ∀ i,M i≤n
  final : ∀ i,CubicOut d (D.run i f) (M i)
  moment : (∑ i, reward γ (D.run i f) (M i))=a

attribute [instance] Protocol.fin Protocol.grp Protocol.size

theorem Protocol.valid (r : Protocol d γ f n a) : Can d γ f n a := by
  rw [← r.moment]
  exact Can.process r.D _ (fun i => ((r.final i).valid γ).raise (r.cap i))

end
end AbelPauli
#print axioms AbelPauli.CubicOut.valid
#print axioms AbelPauli.Protocol.valid
