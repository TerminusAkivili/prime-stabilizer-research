import DecoderChain
open Finset RankTransfer RegisterPath ComplexConjugate Fidelity
open scoped Classical
namespace Weyl
noncomputable section
attribute [local instance] Gauss.dualFinite
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [Fintype X]
    [AddCommGroup Y] [Module (ZMod p) Y] [Fintype Y] {f g : X → ℂ}

open Real Decode

variable (p) in
def retained (f : X → ℂ) := if alpha p (normalize f) ≤ 3/4 then mass f else 0

variable (p) in
theorem markov (f : X → ℂ) : (3:ℝ)/4*(mass f-retained p f) ≤ score p f := by
  unfold retained score
  split
  · rw [sub_self,mul_zero]
    exact mul_nonneg (mass_nonneg _) (alpha_nn p _)
  · next h =>
      rw [sub_zero,mul_comm]
      exact mul_le_mul_of_nonneg_left (not_le.mp h).le (mass_nonneg _)

variable {J : Type} [Fintype J] {K : J → Kernel X Y}

theorem retained_lower (hk : Gate p K) (hd : Drift p K (1/8))
    (hf : mass f=1) (ha : alpha p f ≤ 1/2) :
    (1:ℝ)/6 ≤ ∑ j, retained p (act (K j) f) := by
  have t := (sum_le_sum (s:=univ) (fun j _ => markov p (act (K j) f))).trans (hd f hf)
  rw [← Finset.mul_sum,sum_sub_distrib,hk.conserves,hf] at t
  linarith

/-- Lemma 6.2. The output size, complete record set, and Kraus maps
are chosen outside the quantifier on pure input states. -/
theorem compression (odd : (2:F)≠0) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, ∃ m, m ≤ N ∧
      ∃ (J : Type) (_ : Fintype J) (K : J → Kernel (Register p n) (Register p m)),
        Gate p K ∧ ∀ f, mass f=1 → alpha p f ≤ 1/2 →
          (1:ℝ)/6 ≤ ∑ j, retained p (act (K j) f) := by
  obtain ⟨N,hN,h⟩ := cutoff p
  refine ⟨N,hN,fun n => ?_⟩
  obtain ⟨m,hm,J,j,K,hk,hd⟩ := reduce odd h n
  exact ⟨m,hm,J,j,K,hk,fun _ hf ha => retained_lower hk hd hf ha⟩

variable {δ c : ℝ}

theorem small_uniform (odd : (2:F)≠0) (hd : 0 < δ) (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ m ≤ N, ∀ f : Register p m → ℂ, mass f=1 → alpha p f ≤ 3/4 →
      Stable p δ f (exp (-c)) := by
  choose r hr good using (fun i : Fin (N+1) => compact_small (Register p i.val) odd hd)
  obtain ⟨i,_,hi⟩ := exists_min_image univ r univ_nonempty
  refine ⟨r i,hr i,fun m hm f hf ha => ?_⟩
  let j : Fin (N+1) := ⟨m,by omega⟩
  exact (good j f hf ha).mono (exp_le_exp.mpr (neg_le_neg (hi j (mem_univ _))))

theorem conditional (h : ∀ g : X → ℂ, mass g=1 → alpha p g ≤ 3/4 →
    Stable p δ g (exp (-c))) (f : X → ℂ) :
    Stable p δ f (mass f - retained p f * (1-exp (-c))) := by
  by_cases hn : f=0
  · have hz : mass f=0 := (mass_zero _).mpr hn
    have e : retained p f=0 := by simp [retained,hz]
    rw [e,zero_mul,sub_zero]
    exact Stable.trivial _ _ _
  unfold retained
  split
  · next he =>
      have q := (h _ (unit hn) he).scale (amplitude f)
      rw [restore,amp_sq] at q
      exact q.mono (le_of_eq (by ring))
  rw [zero_mul,sub_zero]
  exact Stable.trivial _ _ _

theorem compressed (odd : (2:F)≠0) (hd : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ n, ∀ f : Register p n → ℂ,
      mass f=1 → alpha p f ≤ 1/2 → Stable p δ f θ := by
  obtain ⟨N,_,g⟩ := compression odd
  obtain ⟨r,hr,u⟩ := small_uniform odd hd N
  have hl : 0 < 1-exp (-r) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  refine ⟨1-1/6*(1-exp (-r)),by linarith [exp_pos (-r)],
    sub_lt_self _ (by positivity),?_⟩
  intro n f hf ha
  obtain ⟨m,hm,J,j,K,k,h⟩ := g n
  have t := k.stable (fun i => conditional (u m hm) (act (K i) f))
  rw [sum_sub_distrib,k.conserves,hf,← sum_mul] at t
  exact t.mono (sub_le_sub_left (mul_le_mul_of_nonneg_right (h f hf ha) hl.le) _)

theorem transport (h : ∀ n, ∀ f : Register p n → ℂ,
    mass f=1 → alpha p f ≤ 1/2 → Stable p δ f c)
    (hf : mass f=1) (ha : alpha p f ≤ 1/2) : Stable p δ f c := by
  let e := (Module.finBasis F X).equivFun
  have ht : mass (f ∘ e.symm)=1 := (mass_move e.toEquiv
    (g:=f ∘ e.symm) (f:=f) (fun x => by simp)).trans hf
  have t := h _ (f ∘ e.symm) ht (by rwa [alpha_change])
  exact t.pull e.toEquiv (aff_linear e) (by intro x; simp)

end
end Weyl
#print axioms Weyl.compression
#print axioms Weyl.compressed
