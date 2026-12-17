import AbelRegroup
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Real Yields
open Fidelity (joint power)
variable {d : ℕ} {γ : ℝ} {J : Type} [Fintype J] {V : J → Type} [∀ j,Fintype (V j)]
  [∀ j,AddCommGroup (V j)] {t : ℕ}

namespace Channel

def prob (D : Channel X J V) (f : X → ℂ) (j : J) := mass (D.run j f)
def out (D : Channel X J V) (f : X → ℂ) (j : J) := pure (D.run j f)

theorem prob_sum (D : Channel X J V) (hf : mass f=1) : ∑ j,D.prob f j=1 :=
  (D.total.total f).trans hf

theorem out_mass (D : Channel X J V) (f : X → ℂ) (j : J) : mass (D.out f j)=1 :=
  pure_mass _

theorem independent [DecidableEq J] (D : Channel X J V) (f : X → ℂ) (b : J → ℝ) (k : J → ℕ)
    (ok : ∀ j,Can d γ (copies (k j) (D.out f j)) (k j) (exp (-(k j:ℝ)*b j))) (R : ℕ) :
    Can d γ (copies R f) R (grouped (D.prob f) b k R) := by
  letI : DecidableEq (Fin R) := fun a b => Classical.propDecidable (a=b)
  let T := D.repetition (Fin R)
  have aux : ∀ s, Can d γ (T.run s (copies R f)) R ((∏ i,D.prob f (s i))*blockMoment b k s) := by
    intro s
    have q := Can.group s (D.out f) (D.out_mass f) _ k ok
    rw [Fintype.card_fin] at q
    have t := Can.purify (d:=d) (γ:=γ) (n:=R) (m:=blockMoment b k s) (fun i => D.run (s i) f) (by
      have c (j : J) : Fintype.card {i // s i=j} = count s j := by
        unfold count
        convert Fintype.card_subtype (fun i => s i=j) using 1
      unfold blockMoment
      simp_rw [← c]
      convert q using 1
      simp only [← Nat.card_eq_fintype_card])
    have e : T.run s (copies R f) = joint (fun i => D.run (s i) f) :=
      together_on (fun i => D.run (s i)) (fun _ => f)
    rw [e]
    exact t
  unfold grouped
  convert Can.process T (fun s => (∏ i,D.prob f (s i))*blockMoment b k s) (f:=copies R f) aux using 1
  congr 1
  ext; simp

theorem repeatable [DecidableEq J] (D : Channel (Fin t → X) J V) (d : ℕ)
    (hg : 0 < γ) (hf : mass f=1) (ht : 0<t) :
    Repeatable (yieldOf d hg hf)
      (fun j => yieldOf d hg (D.out_mass (copies t f) j)) (D.prob (copies t f)) t := by
  intro b k _ ok R _
  exact (D.independent (copies t f) b k ok R).flatten.raise
    (le_mul_of_one_le_left (Nat.zero_le R) ht)

theorem records (D : Channel (Fin t → X) J V) (d : ℕ) (hg : 0 < γ)
    (hf : mass f=1) (ht : 0<t) :
    -log (∑ j, D.prob (copies t f) j * exp (-rate d γ (D.out (copies t f) j))) ≤
      t*rate d γ f :=
  Yields.records _ _ _ t ht (fun _ => mass_nonneg _)
    (D.prob_sum (by rw [mass_copies,hf,one_pow])) (D.repeatable d hg hf ht)

theorem mean (D : Channel (Fin t → X) J V) (d : ℕ) (hg : 0 < γ)
    (hf : mass f=1) (ht : 0<t) :
    (1-exp (-γ)) * (∑ j,D.prob (copies t f) j * rate d γ (D.out (copies t f) j)) ≤
      γ*(t*rate d γ f) :=
  Yields.mean_bound _ _ _ t ht (fun _ => mass_nonneg _)
    (D.prob_sum (by rw [mass_copies,hf,one_pow])) (D.repeatable d hg hf ht)

end Channel

end
end AbelPauli
#print axioms AbelPauli.Channel.records
#print axioms AbelPauli.Channel.mean
