/- Moving a later logical label back through an uninformative measurement.
The exponent of the correcting power depends on the commutation character.
Only the scalar on the selected eigenline uses the observed outcome. -/
import PauliReplacement
namespace PauliFrame
open PauliReplacement Complex
open scoped ComplexConjugate
noncomputable section
variable {ι : Type}

theorem cycle_sum {p : ℕ} (f : ℕ → Vec ι) (h : f p = f 0) :
    (∑ j ∈ Finset.range p, f (j+1)) = ∑ j ∈ Finset.range p, f j := by
  have e := Finset.sum_range_succ' f p
  rw [Finset.sum_range_succ,h] at e
  exact (add_right_cancel e).symm

theorem character {M : Op ι} {z : ℂ} {p : ℕ} (v : Vec ι)
    (hM : powOp M p v = v) (hz : z^p = 1) :
    z • M (outcome p z M v) = outcome p z M v := by
  let f := fun j => z^j • powOp M j v
  have k : f p = f 0 := by simp [f,hM,hz,powOp]
  have e : z • M (packet p z M v) = packet p z M v := by
    rw [packet,map_sum,Finset.smul_sum]
    refine Eq.trans ?_ (cycle_sum f k)
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f]
    rw [map_smul,smul_smul,pow_succ',powOp]
  rw [outcome,map_smul,smul_comm z,e]

theorem eigenvalue {M : Op ι} {z : ℂ} {p : ℕ} (v : Vec ι)
    (hM : powOp M p v = v) (hz : z^p = 1) (h : z ≠ 0) :
    M (outcome p z M v) = z⁻¹ • outcome p z M v := by
  rw [← character v hM hz] at *
  rw [inv_smul_smul₀ h]
  rw [character v hM hz]

theorem commutes (M : Op ι) (v : Vec ι) (p k : ℕ) (z : ℂ) :
    outcome p z M (powOp M k v) = powOp M k (outcome p z M v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [powOp,lift M M M (fun _ => rfl),ih,powOp]

theorem pullback {G M Y : Op ι} {x : Vec ι} {w a : ℂ} {k : ℕ}
    (comm : ∀ v, G (M v) = w • M (G v))
    (act : ∀ v, G (Y v) = a • Y (G v))
    (hm : ∀ v, M (Y v) = Y (M v)) (hx : G x = x) (hk : w^k*a = 1) :
    G (powOp M k (Y x)) = powOp M k (Y x) ∧
    ∀ p z, powOp M p x = x → z^p = 1 → z ≠ 0 →
      outcome p z M (powOp M k (Y x)) = (z⁻¹)^k • Y (outcome p z M x) := by
  constructor
  · have e (n : ℕ) : powOp M n (a • Y x) = a • powOp M n (Y x) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [powOp,ih,map_smul,powOp]
    rw [translate comm,act,hx,e,smul_smul,hk,one_smul]
  · intro p z hp hz hn
    rw [commutes,lift Y M M hm]
    refine eigen_pow ?_ _
    rw [hm,eigenvalue x hp hz hn,map_smul]

/-- A concrete correcting power for qubits and qutrits, obtained without
observing which measurement result occurred. -/
theorem inverse_exponent {w : ℂ} {p b : ℕ} (hw : w^p = 1) (hb : b ≤ p) :
    w^(p-b)*w^b = 1 := by rw [← pow_add,Nat.sub_add_cancel hb,hw]

theorem coin2 {u v : Vec ι} [Fintype ι] {G M : Op ι} {z : ℂ}
    (comm : ∀ x, G (M x) = (-1:ℂ) • M (G x)) (hu : G u = u) (hv : G v = v)
    (g : PauliReplacement.unitary G) (m : PauliReplacement.unitary M)
    (hz : conj z*z = 1) :
    PauliReplacement.inner (outcome 2 z M u) (outcome 2 z M v) =
        PauliReplacement.inner u v / 2 := by
  have d : ∀ i < 2, ∀ j < 2, (-1:ℂ)^i = (-1:ℂ)^j → i = j := by
    intro i hi j hj
    have x : i = 0 ∨ i = 1 := by omega
    have y : j = 0 ∨ j = 1 := by omega
    rcases x with rfl|rfl <;> rcases y with rfl|rfl <;> norm_num
  simpa using replacement (by decide : 0 < 2) comm hu hv g m (by norm_num) hz d

#print axioms character
#print axioms pullback
#print axioms coin2
end
end PauliFrame
