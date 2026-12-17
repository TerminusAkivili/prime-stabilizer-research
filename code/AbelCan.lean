import AbelMeasurements
import PrimeExact
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Real
open Fidelity (joint power mass_power)
variable {d : ℕ} {γ : ℝ} {n k : ℕ} {a b : ℝ}

/-- Finite conversion protocols, evaluated on the specified (possibly
subnormalized) input. The final arguments are an output cap and the
unnormalized exponential moment. Discard means measuring everything. -/
inductive Can (d : ℕ) (γ : ℝ) : {X : Type} → [AddCommGroup X] → [Fintype X] →
    (X → ℂ) → ℕ → ℝ → Prop
  | discard {X : Type} [AddCommGroup X] [Fintype X] (f : X → ℂ) (n : ℕ) : Can d γ f n (mass f)
  | unit (p : ℕ) [Fact p.Prime] (h : p∣d) : Can d γ (Planar.cubicUnit p) 1 (exp (-γ))
  | raise {X : Type} [AddCommGroup X] [Fintype X] {f : X → ℂ} {n k : ℕ} {m : ℝ}
      (h : Can d γ f n m) (le : n≤k) : Can d γ f k m
  | scale {X : Type} [AddCommGroup X] [Fintype X] {f : X → ℂ} {n : ℕ} {m : ℝ}
      (h : Can d γ f n m) (c : ℂ) : Can d γ (c • f) n (‖c‖^2*m)
  | tensor {X Y : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
      {f : X → ℂ} {g : Y → ℂ} {n k : ℕ} {a b : ℝ}
      (h : Can d γ f n a) (t : Can d γ g k b) : Can d γ (pair f g) (n+k) (a*b)
  | process {X J : Type} [AddCommGroup X] [Fintype X] [Fintype J] {V : J → Type}
      [∀ j,AddCommGroup (V j)] [∀ j,Fintype (V j)] {f : X → ℂ} {n : ℕ}
      (D : Channel X J V) (m : J → ℝ) (h : ∀ j,Can d γ (D.run j f) n (m j)) :
      Can d γ f n (∑ j,m j)

omit [AddCommGroup X] [AddCommGroup Y] in
theorem mass_pair (f : X → ℂ) (g : Y → ℂ) : mass (pair f g)=mass f*mass g :=
  Fidelity.mass_outer f g

theorem Can.bounds (h : Can d γ f n a) (hg : 0 < γ) :
    exp (-(n:ℝ)*γ)*mass f ≤ a ∧ a ≤ mass f := by
  induction h with
  | discard f n =>
    exact ⟨mul_le_of_le_one_left (mass_nonneg f) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hg.le)),le_rfl⟩
  | unit p h =>
    rw [Planar.unit_cubic,Nat.cast_one,neg_one_mul,mul_one]
    exact ⟨le_rfl,exp_le_one_iff.mpr (neg_nonpos.mpr hg.le)⟩
  | raise _ le ih =>
    exact ⟨(mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr le)) hg.le))
      (mass_nonneg _)).trans ih.1,ih.2⟩
  | scale _ c ih =>
    rw [mass_scale,mul_left_comm]
    exact ⟨mul_le_mul_of_nonneg_left ih.1 (sq_nonneg _),mul_le_mul_of_nonneg_left ih.2 (sq_nonneg _)⟩
  | tensor _ _ i j =>
    rw [mass_pair,Nat.cast_add,neg_add,add_mul,exp_add,mul_mul_mul_comm]
    have nn := (mul_nonneg (exp_pos _).le (mass_nonneg _)).trans i.1
    exact ⟨mul_le_mul i.1 j.1 (mul_nonneg (exp_pos _).le (mass_nonneg _)) nn,
      mul_le_mul i.2 j.2 ((mul_nonneg (exp_pos _).le (mass_nonneg _)).trans j.1) (mass_nonneg _)⟩
  | process D m _ ih =>
    rw [← D.total.total,mul_sum]
    exact ⟨sum_le_sum fun j _ => (ih j).1,sum_le_sum fun j _ => (ih j).2⟩

theorem Can.pull (h : Can d γ f n a) (e : Y ≃+ X) {v : Y → ℂ} (k : ∀ y,v y=f (e y)) :
    Can d γ v n a := by
  have t : ∀ j,Can d γ ((Channel.turn (Clifford.rename e)).run j v) n a := by
    intro _
    change Can d γ (fun x => v (e.symm x)) n a
    simpa only [k,e.apply_symm_apply] using h
  simpa using Can.process (Channel.turn (Clifford.rename e)) (fun _ => a) (f:=v) t

end
end AbelPauli
#print axioms AbelPauli.Can.bounds
#print axioms AbelPauli.Can.pull
