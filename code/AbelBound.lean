import AbelPrimes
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

variable {u v : Y → ℂ}

def Bound (f : X → ℂ) (a : ℝ) :=
  ∀ (L : Type) [Fintype L] (y : X → ℂ), Decomposes (dict X) L y →
    ‖bracket f y‖^2 ≤ (Fintype.card L : ℝ) * a * mass y

theorem Bound.exact_rank (h : Bound f a) (v : X → ℂ) :
    ‖bracket f v‖^2 ≤ (rank v:ℝ) * a * mass v := by
  simpa only [Fintype.card_fin] using h _ _ (rank_spec v)

theorem Bound.trivial (f : X → ℂ) : Bound f (mass f) := by
  intro L _ y hy
  rcases isEmpty_or_nonempty L with h|h
  · obtain ⟨s,_,rfl⟩ := hy
    simp [bracket]
  have e : (1:ℝ) ≤ Fintype.card L := by exact_mod_cast Fintype.card_pos (α:=L)
  exact (Fidelity.cauchy f y).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (mass_nonneg _) e) (mass_nonneg _))

theorem Bound.mono (hf : Bound f a) (h : a ≤ b) : Bound f b :=
  fun L _ y hy => (hf L y hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (mass_nonneg _))

theorem Bound.scale (hf : Bound f a) (c : ℂ) :
    Bound (c • f) (‖c‖^2*a) := by
  intro L _ y hy
  have e : bracket (c • f) y = conj c * bracket f y := by
    simp [bracket,mul_sum,mul_assoc]
  rw [e,norm_mul,mul_pow,RCLike.norm_conj]
  apply (mul_le_mul_of_nonneg_left (hf L y hy) (sq_nonneg ‖c‖)).trans
  exact le_of_eq (by ring)

theorem Bound.move (hf : Bound f a) (e : X ≃+ Y)
    (he : ∀ x,v (e x) = f x) : Bound v a := by
  intro L _ y hy
  have k := hf L _ (terms_pull e hy)
  have u : mass y = mass (fun x => y (e x)) :=
    Fidelity.mass_move (f:=fun x => y (e x)) e.toEquiv (g:=y) (fun _ => rfl)
  have eq : bracket f (fun x => y (e x))=bracket v y :=
    Fintype.sum_equiv e.toEquiv _ _ (fun x => by simp [he])
  rw [eq,← u] at k;exact k

theorem Bound.pull (hf : Bound f a) (e : Y ≃+ X)
    (he : ∀ y,v y=f (e y)) : Bound v a :=
  hf.move e.symm (fun x => by rw [he,AddEquiv.apply_symm_apply])

theorem Bound.left (hg : Bound u b) (hb : 0 ≤ b) (f : X → ℂ) :
    Bound (pair f u) (mass f * b) := by
  intro L _ y hy
  let v (x : X) (z : Y) := y (x,z)
  have d (x : X) : Decomposes (dict Y) L (v x) := (Channel.read X Y).safe x |>.terms hy
  have q := weighted_square (fun x => conj (f x)*bracket u (v x))
    (fun x => ‖f x‖^2) (fun x => (Fintype.card L : ℝ)*b*mass (v x))
    (fun _ => sq_nonneg _) (fun _ => mul_nonneg (by positivity) (mass_nonneg _))
    (fun x => by
      rw [norm_mul,mul_pow,RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (hg L _ (d x)) (sq_nonneg _))
  have ey : (∑ x, mass (v x)) = mass y := by simp only [v,mass,Fintype.sum_prod_type]
  have eu : (∑ x, conj (f x)*bracket u (v x)) = bracket (pair f u) y := by
    simp only [v,bracket,pair,Fintype.sum_prod_type,map_mul,mul_sum,mul_assoc]
  rw [eu,← Finset.mul_sum,ey] at q
  exact q.trans (le_of_eq (by unfold mass; ring))

theorem ApproxInput.base (h : ApproxInput d) (q : Divisor d) (n : ℕ) :
    Bound (copies n (Planar.cubicUnit q.val)) ((2:ℝ)^(-((n:ℝ)/5000))) := by
  intro L _ v hv
  by_cases z : v=0
  · simp [z,mass,bracket]
  have a : 0<mass v := (mass_nonneg _).lt_of_ne (Ne.symm (mt (mass_zero _).mp z))
  exact ((div_le_iff₀ a).mp (h q n v z)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (rank_le hv)) (by positivity)) a.le)

end
end AbelPauli
#print axioms AbelPauli.Bound.left
#print axioms AbelPauli.ApproxInput.base
