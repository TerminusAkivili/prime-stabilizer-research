/- A stabilizer check G fixes the current code. A measured unitary M
with G M = w M G sends that code to pairwise orthogonal translates.
On the code every Fourier outcome preserves the entire Gram matrix up to
1/p. This statement allows an arbitrary reference system in the index. -/
import PureRefinement
import Mathlib.Tactic.FieldSimp

namespace PauliReplacement
open Complex
open scoped ComplexConjugate
noncomputable section

abbrev Vec (ι : Type) := ι → ℂ
abbrev Op (ι : Type) := Vec ι →ₗ[ℂ] Vec ι
variable {ι κ : Type}

def powOp (M : Op ι) : ℕ → Vec ι → Vec ι
  | 0, v => v
  | n+1, v => M (powOp M n v)

def packet (p : ℕ) (z : ℂ) (M : Op ι) (v : Vec ι) :=
  ∑ j ∈ Finset.range p, z^j • powOp M j v

def outcome (p : ℕ) (z : ℂ) (M : Op ι) (v : Vec ι) :=
  (p:ℂ)⁻¹ • packet p z M v

theorem translate {M G : Op ι} {w : ℂ}
    (h : ∀ x, G (M x) = w • M (G x)) (j : ℕ) (x : Vec ι) :
    G (powOp M j x) = w^j • powOp M j (G x) := by
  induction j with
  | zero => simp [powOp]
  | succ j ih =>
    rw [powOp,powOp,h,ih,map_smul,smul_smul,pow_succ']
    
theorem eigen_pow {M : Op ι} {v : Vec ι} {a : ℂ} (h : M v = a • v) (n : ℕ) :
    powOp M n v = a^n • v := by
  induction n with
  | zero => simp [powOp]
  | succ n ih =>
    rw [powOp,ih,map_smul,h,smul_smul,pow_succ]

theorem forced {M : Op ι} {v : Vec ι} {a z : ℂ} {p : ℕ} (hp : 0 < p)
    (h : M v = a • v) (hz : (z*a)^p = 1) :
    outcome p z M v = if z*a = 1 then v else 0 := by
  have g : packet p z M v = (∑ j ∈ Finset.range p, (z*a)^j) • v := by
    rw [Finset.sum_smul]
    simp only [packet,eigen_pow h,mul_pow,smul_smul]
  rw [outcome,g]
  have n : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  split
  · rename_i h
    simp [h,Finset.card_range,smul_smul,n]
  · rename_i h
    have k : (∑ j ∈ Finset.range p, (z*a)^j) = 0 := by
      have r := geom_sum_mul (z*a) p
      rw [hz,sub_self] at r
      exact (mul_eq_zero.mp r).resolve_right (sub_ne_zero.mpr h)
    rw [k,zero_smul,smul_zero]

theorem lift (E : Vec κ →ₗ[ℂ] Vec ι) (M : Op ι) (L : Op κ)
    (h : ∀ x, M (E x) = E (L x)) (p : ℕ) (z : ℂ) (v : Vec κ) :
    outcome p z M (E v) = E (outcome p z L v) := by
  have k (j : ℕ) : powOp M j (E v) = E (powOp L j v) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [powOp,ih,h,powOp]
  simp only [outcome,packet,map_smul,map_sum,k]

variable [Fintype ι]
def inner (u v : Vec ι) := ∑ i, conj (u i) * v i
def unitary (A : Op ι) := ∀ u v, inner (A u) (A v) = inner u v

theorem scale (u v : Vec ι) (a b : ℂ) :
    inner (a • u) (b • v) = (conj a*b) * inner u v := by
  simp only [inner,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

theorem sum_left (p : ℕ) (f : ℕ → Vec ι) (v : Vec ι) :
    inner (∑ i ∈ Finset.range p, f i) v = ∑ i ∈ Finset.range p, inner (f i) v := by
  simp only [inner,Finset.sum_apply,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem sum_right (p : ℕ) (u : Vec ι) (f : ℕ → Vec ι) :
    inner u (∑ i ∈ Finset.range p, f i) = ∑ i ∈ Finset.range p, inner u (f i) := by
  simp only [inner,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem separate {u v : Vec ι} {G : Op ι} {a b : ℂ} (h : unitary G)
    (hu : G u = a • u) (hv : G v = b • v) (ha : conj a*a = 1) (hne : a ≠ b) :
    inner u v = 0 := by
  have k := h u v
  rw [hu,hv,scale] at k
  have t : conj a * b ≠ 1 := by
    intro e
    exact hne (mul_left_cancel₀ (show conj a ≠ 0 by
      intro q
      rw [q,zero_mul] at ha
      exact zero_ne_one ha) (ha.trans e.symm))
  exact (mul_eq_zero.mp (show (conj a*b-1)*inner u v = 0 by
    rw [sub_mul,k,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr t)

theorem translate_inner {u v : Vec ι} {G M : Op ι} {w : ℂ} {p : ℕ}
    (comm : ∀ x, G (M x) = w • M (G x)) (hu : G u = u) (hv : G v = v)
    (g : unitary G) (m : unitary M) (hw : conj w*w = 1)
    (distinct : ∀ i < p, ∀ j < p, w^i = w^j → i = j)
    {i j : ℕ} (hi : i < p) (hj : j < p) :
    inner (powOp M i u) (powOp M j v) = if i = j then inner u v else 0 := by
  split
  · rename_i e
    rw [e]
    clear hi hj e
    induction j with
    | zero => rfl
    | succ j ih => rw [powOp,powOp,m,ih]
  · rename_i ne
    apply separate g (a := w^i) (b := w^j)
    · rw [translate comm,hu]
    · rw [translate comm,hv]
    · rw [map_pow,← mul_pow,hw,one_pow]
    · exact fun e => ne (distinct i hi j hj e)

theorem packet_inner {u v : Vec ι} {G M : Op ι} {w z : ℂ} {p : ℕ}
    (comm : ∀ x, G (M x) = w • M (G x)) (hu : G u = u) (hv : G v = v)
    (g : unitary G) (m : unitary M) (hw : conj w*w = 1) (hz : conj z*z = 1)
    (distinct : ∀ i < p, ∀ j < p, w^i = w^j → i = j) :
    inner (packet p z M u) (packet p z M v) = (p:ℂ)*inner u v := by
  rw [packet,packet,sum_left]
  calc
    _ = ∑ _i ∈ Finset.range p, inner u v := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [sum_right,Finset.sum_eq_single_of_mem i hi]
      · rw [scale,translate_inner comm hu hv g m hw distinct
          (Finset.mem_range.mp hi) (Finset.mem_range.mp hi)]
        rw [if_pos rfl,map_pow,← mul_pow,hz,one_pow,one_mul]
      · intro j hj hji
        rw [scale,translate_inner comm hu hv g m hw distinct
          (Finset.mem_range.mp hi) (Finset.mem_range.mp hj),if_neg hji.symm,mul_zero]
    _ = _ := by simp

theorem replacement {u v : Vec ι} {G M : Op ι} {w z : ℂ} {p : ℕ}
    (hp : 0 < p) (comm : ∀ x, G (M x) = w • M (G x))
    (hu : G u = u) (hv : G v = v) (g : unitary G) (m : unitary M)
    (hw : conj w*w = 1) (hz : conj z*z = 1)
    (distinct : ∀ i < p, ∀ j < p, w^i = w^j → i = j) :
    inner (outcome p z M u) (outcome p z M v) = inner u v / (p:ℂ) := by
  have n : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [outcome,outcome,scale,packet_inner comm hu hv g m hw hz distinct]
  rw [map_inv₀,map_natCast]
  field_simp

omit [Fintype ι] in
/-- The compensating power k depends only on commutation phases, not the
observed outcome z. This transports an old logical action to the new code. -/
theorem logical_action {x : Vec ι} {G M Y : Op ι} {w a : ℂ} {k : ℕ}
    (comm : ∀ v, G (M v) = w • M (G v))
    (act : ∀ v, Y (M v) = a • M (Y v))
    (hy : G (Y x) = Y x) (hk : a * w^k = 1) (p : ℕ) (z : ℂ) :
    outcome p z M (Y x) = powOp G k (Y (outcome p z M x)) := by
  have distribute (n : ℕ) (b : ℂ) (v : Vec ι) :
      powOp G n (b • v) = b • powOp G n v := by
    induction n with
    | zero => rfl
    | succ n ih => rw [powOp,ih,map_smul,powOp]
  have sums (n : ℕ) (v : ℕ → Vec ι) :
      powOp G n (∑ j ∈ Finset.range p, v j) =
        ∑ j ∈ Finset.range p, powOp G n (v j) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [powOp,ih,map_sum]; rfl
  rw [outcome,outcome,packet,packet,map_smul,map_sum,distribute,sums]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j _
  have h : G (powOp M j (Y x)) = w^j • powOp M j (Y x) := by
    rw [translate comm,hy]
  rw [map_smul,translate act,distribute,distribute,eigen_pow h,smul_smul (a^j)]
  rw [← pow_mul,Nat.mul_comm j k,pow_mul,← mul_pow,hk,one_pow,one_smul]

#print axioms replacement
#print axioms forced
#print axioms lift
#print axioms logical_action
end
end PauliReplacement
