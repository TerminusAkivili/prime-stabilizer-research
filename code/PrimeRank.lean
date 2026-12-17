import PrimeProductRate

/- Ranks are natural-number minima. A complex coefficient can
be absorbed in an eigenline representative. Zero summands pad a
decomposition without changing either minimum. -/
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

open Real PauliLine

variable (p) in
def expansion (n : ℕ) (f : X → ℂ) := Decomposes {v | v=0 ∨ Ray p v} (Fin n) f

variable (p) in
def rank (f : X → ℂ) := sInf {n | expansion p n f}

variable (p) in
def approxRank (ε : ℝ) (f : X → ℂ) :=
  sInf {n : ℕ | ∃ v : X → ℂ, distanceSq f v ≤ ε^2 ∧ rank p v=n}

def fidelity {X : Type} [Fintype X] (f v : X → ℂ) := ‖bracket f v‖^2 / mass v

variable {n : ℕ} {ε a δ : ℝ}

theorem expand_basis (odd : (2:F)≠0) (f : X → ℂ) :
    expansion p (Fintype.card X) f := by
  let t (x y : X) := f x * (if y=x then (1:ℂ) else 0)
  have hg (x : X) : Gauss.Form p (t x) :=
    (Gauss.Form.const p _).mul (Gauss.Form.delta (a:=fun y : X => y)
      (b:=fun _ => x) (by intro y z; simp) (by intro y z; simp))
  let e := (Fintype.equivFin X).symm
  refine ⟨fun i => t (e i),fun i =>
    or_iff_not_imp_left.mpr ((hg _).to_ray odd),?_⟩
  rw [Equiv.sum_comp e t]
  funext y
  simp [t]

theorem rank_spec (odd : (2:F)≠0) (f : X → ℂ) : expansion p (rank p f) f :=
  Nat.sInf_mem (s:={n | expansion p n f}) ⟨_,expand_basis odd _⟩

omit [Fintype X] in
theorem rank_le (h : expansion p n f) : rank p f ≤ n :=
  Nat.sInf_le (s:={m | expansion p m f}) h

variable (p ε) in
theorem approx_spec (f : X → ℂ) :
    ∃ v, distanceSq f v ≤ ε^2 ∧ rank p v=approxRank p ε f := by
  apply Nat.sInf_mem (s:={n : ℕ | ∃ v : X → ℂ, distanceSq f v ≤ ε^2 ∧ rank p v=n})
  exact ⟨_,f,by simp [distanceSq,mass,sq_nonneg],rfl⟩

theorem approx_le (h : distanceSq f g ≤ ε^2) (p : ℕ) [Fact p.Prime]
    [Module (ZMod p) X] : approxRank p ε f ≤ rank p g :=
  Nat.sInf_le (s:={n : ℕ | ∃ v : X → ℂ, distanceSq f v ≤ ε^2 ∧ rank p v=n}) ⟨g,h,rfl⟩

theorem bound_rank (odd : (2:F)≠0) (hf : Bound p f a) (v : X → ℂ) :
    ‖bracket f v‖^2 ≤ rank p v*a*mass v := by
  simpa only [Fintype.card_fin] using hf _ v (of_rays (rank_spec odd v) odd)

theorem bound_fidelity (odd : (2:F)≠0) (hf : Bound p f a) (v : X → ℂ) (hv : v≠0) :
    fidelity f v ≤ rank p v*a :=
  (div_le_iff₀ ((mass_nonneg _).lt_of_ne (Ne.symm (mt (mass_zero _).mp hv)))).mpr
    (bound_rank odd hf v)

theorem bound_approx (odd : (2:F)≠0) (hf : Bound p f (exp (-a))) (hu : mass f=1)
    (hε : 0 ≤ ε) (he : ε < 1) : (1-ε^2)*exp a ≤ approxRank p ε f := by
  obtain ⟨v,hv,r⟩ := approx_spec p ε f
  have hp : 0 < mass v := by
    apply (mass_nonneg _).lt_of_ne
    intro e
    rw [(mass_zero _).mp e.symm,distanceSq,sub_zero,hu] at hv
    nlinarith
  have h := (sub_le_sub_left hv 1).trans (distance_bound f v hu hp _ (bound_rank odd hf v))
  rw [r,Real.exp_neg,← div_eq_mul_inv] at h
  exact (le_div_iff₀ (exp_pos _)).mp h

theorem normalized_rank (odd : (2:F)≠0) {c : ℂ} (hc : c≠0) (f : X → ℂ) :
    rank p (c • f)=rank p f := by
  have le (g : X → ℂ) (d : ℂ) (hd : d≠0) : rank p (d • g) ≤ rank p g := by
    obtain ⟨s,h,e⟩ := rank_spec odd g
    apply rank_le
    refine ⟨fun i => d • s i,fun i => ?_,?_⟩
    · rcases h i with ht|ht
      · exact Or.inl (by simp [ht])
      exact Or.inr (scale_ray odd ht hd)
    · rw [← Finset.smul_sum,e]
  exact le_antisymm (le _ _ hc)
    (by simpa only [inv_smul_smul₀ hc] using le (c • f) _ (inv_ne_zero hc))

end
end Weyl
#print axioms Weyl.rank_spec
#print axioms Weyl.bound_approx
