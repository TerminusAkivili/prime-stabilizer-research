import AbelRank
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
open Fidelity (joint power)
variable {L I : Type} [Fintype I] [Fintype L] {d n k p : ℕ} {a b γ : ℝ}

abbrev Divisor (d : ℕ) := ↥d.primeFactors
instance primeDivisor (q : Divisor d) : Fact q.val.Prime :=
  ⟨(Nat.mem_primeFactors.mp q.property).1⟩

def parts (d : ℕ) : ℕ := Fintype.card (Divisor d)
def topCopies (d : ℕ) := d.primeFactors.sup unitsNeeded

theorem has_prime (hd : 2≤d) : Nonempty (Divisor d) := by
  obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  exact ⟨⟨p,Nat.mem_primeFactors.mpr ⟨hp,h,by omega⟩⟩⟩

theorem parts_pos (hd : 2≤d) : 0 < parts d := Fintype.card_pos_iff.mpr (has_prime hd)

theorem top_le (q : Divisor d) : unitsNeeded q.val ≤ topCopies d := le_sup q.property

theorem top_pos (hd : 2≤d) : 0 < topCopies d := by
  obtain ⟨q⟩ := has_prime hd
  exact (units_pos _).trans_le (top_le q)

theorem common_prime (hd : 2≤d) (m : Divisor d → ℕ) :
    ∃ q, (∑ i, m i) ≤ parts d * m q := by
  haveI := has_prime hd
  obtain ⟨q,_,hq⟩ := exists_max_image univ m univ_nonempty
  exact ⟨q, (sum_le_sum (fun i hi => hq i hi)).trans_eq
    (by rw [sum_const,card_univ,smul_eq_mul];rfl)⟩

def discountRate (d : ℕ) : ℝ := log 2 / (5000*parts d)

theorem discount_pos (hd : 2≤d) : 0<discountRate d := by
  have t := parts_pos hd
  exact div_pos (log_pos (by norm_num)) (by positivity)

theorem discount_le (hd : 2≤d) (h : n ≤ parts d * k) :
    (2:ℝ)^(-((k:ℝ)/5000)) ≤ exp (-discountRate d*n) := by
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),exp_le_exp]
  have t : 0 < (parts d:ℝ) := by exact_mod_cast parts_pos hd
  have u : (n:ℝ)≤(parts d:ℝ)*k := by exact_mod_cast h
  unfold discountRate
  field_simp
  linarith only [u]

/-- The two separate hypotheses in (7.1), with rank minimized over
the actual Pauli rays on each prime system, including p=2 if needed. -/
def ExactInput (d : ℕ) :=
  ∀ (q : Divisor d) (n : ℕ),
    (2:ℝ)^((n:ℝ)/200) ≤ rank (copies n (Planar.cubicUnit q.val))

def ApproxInput (d : ℕ) :=
  ∀ (q : Divisor d) (n : ℕ) (v : (Fin n → Triple q.val) → ℂ), v ≠ 0 →
    Weyl.fidelity (copies n (Planar.cubicUnit q.val)) v ≤
      (rank v:ℝ)*(2:ℝ)^(-((n:ℝ)/5000))

end
end AbelPauli
#print axioms AbelPauli.common_prime
#print axioms AbelPauli.discount_le
