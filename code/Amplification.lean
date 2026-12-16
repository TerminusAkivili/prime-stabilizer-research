import Samples
open RankTransfer Finset Real ComplexConjugate

namespace Amplification
noncomputable section
variable {I K J : Type} [Fintype I] [Fintype K] [Fintype J]

open scoped Classical
def delta (e : I) (i : I) : ℂ := if i=e then 1 else 0

structure Twirl (A : Set (I → ℂ)) (e : I) (J : Type) [Fintype J] where
  phase : J → I → ℂ
  unitary : ∀ j i, ‖phase j i‖ = 1
  fixed : ∀ j, phase j e = 1
  kill : ∀ i, i ≠ e → ∑ j, phase j i = 0
  closed : ∀ j, ∀ x ∈ A, phase j * x ∈ A

variable {A : Set (I → ℂ)} {e : I}

omit [Fintype I] in
theorem product_kill (T : Twirl A e J) (n : ℕ) (x : Fin n → I)
    (h : x ≠ fun _ => e) :
    ∑ j : Fin n → J, ∏ k, T.phase (j k) (x k) = 0 := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => J) (fun k j => T.phase j (x k))]
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ k) (T.kill _ hk)

theorem twirled [Nonempty J] (T : Twirl A e J)
    (n : ℕ) (B : Set ((Fin n → I) → ℂ)) (tensor : tensorClosed A n B)
    (sc : ∀ a : ℂ, ∀ y ∈ B, a • y ∈ B)
    (v : I → ℂ) (hv : v e = 1) (rank : Decomposes A K v) :
    ∃ (L : Type) (_ : Fintype L) (y : (Fin n → I) → ℂ),
      y (fun _ => e) = 1 ∧ distanceSq y (delta (fun _ => e)) ≤ 1/100 ∧
      Decomposes B L y ∧ (Fintype.card L : ℝ) ≤ 101*(mass v * Fintype.card K)^n := by
  let o : Fin n → I := fun _ => e
  let z (j : Fin n → J) (x : Fin n → I) := ∏ k, T.phase (j k) (x k) * v (x k)
  let f (j : Fin n → J) := z j - delta o
  have fixed (j) : f j o = 0 := by simp [f,z,delta,o,T.fixed,hv]
  have mean : ∑ j, f j = 0 := by
    funext x
    rw [Finset.sum_apply]
    by_cases hx : x=o
    · simp [hx,fixed]
    · simp only [f,z,Pi.sub_apply,delta,if_neg hx,sub_zero,prod_mul_distrib,
        ← sum_mul,product_kill T n x hx,zero_mul,Pi.zero_apply]
  have norm (j) : mass (f j) ≤ mass v ^ n := by
    rw [← mass_copies v n]
    apply sum_le_sum
    intro x _
    by_cases hx : x=o
    · simp [hx,fixed]
    · simp [f,z,delta,hx,copies,norm_prod,T.unitary]
  have decomp (j) : Decomposes B (Fin n → K) (delta o+f j) := by
    rw [show delta o+f j = z j from add_sub_cancel _ _]
    obtain ⟨g,hg,ge⟩ := rank
    refine ⟨fun a x => ∏ k, T.phase (j k) (x k) * g (a k) (x k),
        fun a => tensor (fun k => T.phase (j k) * g (a k))
          (fun k => T.closed _ _ (hg _)),?_⟩
    funext x
    simp only [sum_apply,z,← ge]
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => K)
      (fun k t => T.phase (j k) (x k) * g t (x k))]
    simp [Finset.mul_sum]
  have m : 1 ≤ mass v := by
    have h := single_le_sum (f := fun i => ‖v i‖^2) (s:=univ)
       (fun i _ => sq_nonneg _) (mem_univ e)
    simpa [hv,mass] using h
  let r := ⌈100*mass v^n⌉₊
  have rge : 100*mass v^n ≤ r := Nat.le_ceil _
  have hmp : 1 ≤ mass v ^ n := one_le_pow₀ m
  have rp : 0 < r := by
    have : (0:ℝ) < r := by linarith
    exact_mod_cast this
  obtain ⟨y,hy,dy,ry⟩ := average B (delta o) sc f mean _ norm decomp o fixed r rp rge
  refine ⟨Fin r × (Fin n → K),inferInstance,y,hy.trans (by simp [delta,o]),dy,ry,?_⟩
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Nat.cast_mul,Nat.cast_pow,
    mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ceil : (r:ℝ) < 100*mass v^n+1 := Nat.ceil_lt_add_one (by linarith)
  linarith


def HighAccuracy (A : Set (I → ℂ)) (e : I) (price : ℝ) : Prop :=
  ∀ (L : Type) [Fintype L] (y : I → ℂ), y e=1 →
    distanceSq y (delta e) ≤ 1/100 → Decomposes A L y → price ≤ (Fintype.card L : ℝ)

/-- The step can absorb both divisibility requirements and a fixed
    lower bound on the length of a block. The high-accuracy premise is
    tested on normalized target coefficients, including entangled sums. -/
theorem fidelity [Nonempty J] (T : Twirl A e J) (scale : ∀ a : ℂ, ∀ y ∈ A, a • y ∈ A)
    (price : ℝ) (hp : 0 < price) (step : ℕ) (hs : 0 < step)
    (B : (n : ℕ) → Set ((Fin n → I) → ℂ))
    (sc : ∀ n, ∀ a : ℂ, ∀ y ∈ B n, a • y ∈ B n)
    (tensor : ∀ n, tensorClosed A n (B n))
    (localRank : ∀ k : ℕ, 0 < k →
      HighAccuracy (B (step*k)) (fun _ => e) (price^(step*k)))
    (v : I → ℂ) (rank : Decomposes A K v) :
    ‖v e‖^2 * price ≤ (Fintype.card K : ℝ)*mass v := by
  have nn := mass_nonneg v
  by_cases zero : v e=0
  · simp [zero]
    positivity
  let u := (v e)⁻¹ • v
  have un : u e=1 := by simp [u,zero]
  have ur : Decomposes A K u := by
    obtain ⟨g,hg,he⟩ := rank
    exact ⟨fun k => (v e)⁻¹ • g k, fun k => scale _ _ (hg k),by rw [← smul_sum,he]⟩
  have powbound : price ≤ mass u * Fintype.card K := by
    have nn' := mass_nonneg u
    apply (pow_le_pow_iff_left₀ hp.le (by positivity) hs.ne').mp
    apply remove_constant (U:=101) (by positivity)
    intro k hk
    obtain ⟨L,inst,y,hy,dy,ry,b⟩ := twirled T (step*k) (B _) (tensor _) (sc _) u un ur
    rw [← pow_mul,← pow_mul]
    exact (localRank k hk L y hy dy ry).trans b
  dsimp [u] at powbound
  rw [times,norm_inv,inv_pow,mul_assoc,inv_mul_eq_div] at powbound
  rw [mul_comm, mul_comm (Fintype.card K:ℝ)]
  exact (le_div_iff₀ (by positivity : 0 < ‖v e‖ ^ 2)).mp powbound

end
end Amplification
#print axioms Amplification.fidelity
