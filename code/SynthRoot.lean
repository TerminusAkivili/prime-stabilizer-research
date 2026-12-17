import AbelSix
import AbelBranch
import FieldReturn
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}

def period (p : ℕ) := if p=2 then 4 else p
def root (p : ℕ) [Fact p.Prime] : ℂ :=
  if p=2 then Complex.I else ZMod.stdAddChar (1:ZMod p)

theorem period_gt (p : ℕ) [Fact p.Prime] : 1<period p := by
  unfold period;split
  · decide
  exact (Fact.out:p.Prime).one_lt

theorem period_dvd (p : ℕ) : p ∣ period p := by
  unfold period;split
  · subst p;decide
  exact dvd_refl _

theorem root_I : root 2=Complex.I := rfl

theorem primitive (p : ℕ) [Fact p.Prime] : IsPrimitiveRoot (root p) (period p) := by
  by_cases e : p=2
  · subst p
    change IsPrimitiveRoot Complex.I 4
    have t := Complex.isPrimitiveRoot_exp 4 (by decide)
    rw [show 2*(Real.pi:ℂ)*Complex.I/↑(4:ℕ)=(Real.pi:ℂ)/2*Complex.I by push_cast;ring,
      Complex.exp_pi_div_two_mul_I] at t
    exact t
  rw [root,period,if_neg e,if_neg e]
  rw [IsPrimitiveRoot.iff_def]
  simp only [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one,
    ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N:=p)),ZMod.injective_stdAddChar.eq_iff,
    ZMod.natCast_eq_zero_iff]
  simp

theorem root_int (p : ℕ) [Fact p.Prime] : IsIntegral ℤ (root p) :=
  (primitive p).isIntegral (by have := period_gt p;omega)

theorem root_norm (p : ℕ) [Fact p.Prime] : ‖root p‖=1 :=
  (primitive p).norm'_eq_one (by have := period_gt p;omega)

theorem root_ne (p : ℕ) [Fact p.Prime] : root p≠0 :=
  fun h => zero_ne_one ((norm_zero).symm.trans ((congrArg norm h.symm).trans (root_norm p)))

def K (p : ℕ) [Fact p.Prime] : Subfield ℂ :=
  (IntermediateField.adjoin ℚ {root p}).toSubfield

def ringP (p : ℕ) [Fact p.Prime] : Subring ℂ := Subring.closure {root p,(p:ℂ)⁻¹}

theorem root_K (p : ℕ) [Fact p.Prime] : root p∈K p :=
  IntermediateField.subset_adjoin ℚ _ rfl

theorem root_R (p : ℕ) [Fact p.Prime] : root p∈ringP p :=
  Subring.subset_closure (by simp)

theorem inverse_R (p : ℕ) [Fact p.Prime] : (p:ℂ)⁻¹∈ringP p :=
  Subring.subset_closure (by simp)

theorem sub_K : ringP p ≤ (K p).toSubring := by
  rw [ringP,Subring.closure_le]
  rintro _ (rfl|h)
  · exact root_K p
  rw [Set.mem_singleton_iff] at h;rw [h];exact (K p).inv_mem (by simp)

theorem root_order (h : z^period p=1) : ∃ k<period p,root p^k=z := by
  haveI : NeZero (period p) := ⟨by have := period_gt p;omega⟩
  exact (primitive p).eq_pow_of_pow_eq_one h

theorem in_ring (h : z^period p=1) : z∈ringP p := by
  obtain ⟨i,_,rfl⟩ := root_order h
  exact (ringP p).pow_mem (root_R p) _

theorem in_ring_p (h : z^p=1) : z∈ringP p := by
  obtain ⟨i,e⟩ := period_dvd p
  apply in_ring;rw [e,pow_mul,h,one_pow]

theorem ring_star (h : z∈ringP p) : conj z∈ringP p := by
  induction h using Subring.closure_induction with
  | mem x e =>
    rcases e with rfl|t
    · apply in_ring;rw [← map_pow,(primitive p).pow_eq_one,map_one]
    rw [Set.mem_singleton_iff] at t;rw [t,map_inv₀,map_natCast];exact inverse_R p
  | zero => simp
  | one => simp
  | add _ _ _ _ h k => rw [map_add];exact (ringP p).add_mem h k
  | neg _ _ h => rw [map_neg];exact (ringP p).neg_mem h
  | mul _ _ _ _ h k => rw [map_mul];exact (ringP p).mul_mem h k

end
end Synthesis
#print axioms Synthesis.primitive
#print axioms Synthesis.ring_star
