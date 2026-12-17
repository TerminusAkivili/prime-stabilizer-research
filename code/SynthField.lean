import SynthRoot
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}

theorem rational_int (p : ℕ) [Fact p.Prime] : IsIntegral ℚ (root p) :=
  (root_int p).tower_top

instance field_finite (p : ℕ) [Fact p.Prime] : FiniteDimensional ℚ (K p) :=
  IntermediateField.adjoin.finiteDimensional (rational_int p)

theorem K_mem (h : z∈K p) : z∈Algebra.adjoin ℚ ({root p} : Set ℂ) := by
  rwa [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (rational_int p).isAlgebraic]

theorem clear (g : root p∈R) (h : z∈K p) : ∃ d : ℕ,0<d ∧ (d:ℂ)*z∈R := by
  replace h := K_mem h
  induction h using Algebra.adjoin_induction with
  | mem x e =>
    rw [Set.mem_singleton_iff] at e;exact ⟨1,one_pos,by simpa [e] using g⟩
  | algebraMap r =>
    refine ⟨r.den,r.den_pos,?_⟩
    change (r.den:ℂ)*(r:ℂ)∈R
    rw [Rat.cast_def, mul_div_cancel₀ _ (by exact_mod_cast r.den_ne_zero)]
    simp
  | add a b _ _ ha hb =>
    obtain ⟨d,u,w⟩ := ha;obtain ⟨e,v,k⟩ := hb
    refine ⟨d*e,Nat.mul_pos u v,?_⟩
    rw [Nat.cast_mul,show (d:ℂ)*e*(a+b)=e*(d*a)+d*(e*b) by ring]
    exact R.add_mem (R.mul_mem (show (e:ℂ)∈R by simp) w) (R.mul_mem (show (d:ℂ)∈R by simp) k)
  | mul a b _ _ ha hb =>
    obtain ⟨d,u,w⟩ := ha;obtain ⟨e,v,k⟩ := hb
    exact ⟨d*e,Nat.mul_pos u v,by rw [Nat.cast_mul,mul_mul_mul_comm];exact R.mul_mem w k⟩

theorem clear_ring (p : ℕ) [Fact p.Prime] : ∀ z∈K p,∃ d : ℕ,0<d ∧ (d:ℂ)*z∈ringP p :=
  fun _ => clear (root_R p)

theorem K_star (h : z∈K p) : conj z∈K p := by
  obtain ⟨d,u,v⟩ := clear_ring p _ h
  have a := ring_star v
  rw [map_mul,map_natCast] at a
  have b : (d:ℂ)≠0 := by exact_mod_cast u.ne'
  have k : (d:ℂ)*conj z∈K p := sub_K a
  simpa only [inv_mul_cancel_left₀ b] using (K p).mul_mem
    ((K p).inv_mem (show (d:ℂ)∈K p by simp)) k

theorem K_le (e : root p∈L) : K p ≤ L := by
  intro z h
  obtain ⟨d,u,v⟩ := clear (R:=L.toSubring) e h
  have b : (d:ℂ)≠0 := by exact_mod_cast u.ne'
  simpa only [inv_mul_cancel_left₀ b] using
    L.mul_mem (L.inv_mem (show (d:ℂ)∈L by simp)) v

theorem root_dagger (p : ℕ) [Fact p.Prime] : conj (root p)=(root p)⁻¹ := by
  symm;apply inv_eq_of_mul_eq_one_left
  rw [Complex.conj_mul',root_norm];simp

end
end Synthesis
#print axioms Synthesis.field_finite
#print axioms Synthesis.clear
#print axioms Synthesis.K_star
#print axioms Synthesis.K_le
#print axioms Synthesis.root_dagger
