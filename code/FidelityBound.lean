import GaussRay
import RegisterGram

/- Bounds homogeneous in the target and the approximant. The cost
includes the squared norm of the target. The zero vector belongs to
the dictionary. No factorization is required of an approximant. -/
open Finset RankTransfer RegisterPath ComplexConjugate
open scoped Classical
namespace Fidelity
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Fintype X] [Fintype Y] [Fintype Z]
    {f : X → ℂ} {g : Y → ℂ} {a b δ : ℝ}

def dict (p : ℕ) [Fact p.Prime] (X : Type) [AddCommGroup X] : Set (X → ℂ) :=
  {z | Gauss.Form p z}

def Bound (p : ℕ) [Fact p.Prime] {X : Type} [AddCommGroup X] [Fintype X]
    (f : X → ℂ) (a : ℝ) :=
  ∀ (L : Type) [Fintype L] (y : X → ℂ), Decomposes (dict p X) L y →
    ‖bracket f y‖^2 ≤ (Fintype.card L : ℝ) * a * mass y

omit [AddCommGroup X] in
theorem cauchy (f y : X → ℂ) : ‖bracket f y‖^2 ≤ mass f * mass y :=
  weighted_square _ _ _ (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun i => by simp [mul_pow])

omit [AddCommGroup X] in
theorem mass_zero (f : X → ℂ) : mass f = 0 ↔ f = 0 := by
  rw [mass,sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  simp [funext_iff]

omit [AddCommGroup X] in
theorem mass_scale (c : ℂ) (f : X → ℂ) : mass (c • f) = ‖c‖^2 * mass f := by
  simp [mass,mul_pow,mul_sum]

omit [AddCommGroup X] [AddCommGroup Y] in
theorem mass_outer (f : X → ℂ) (g : Y → ℂ) : mass (outer f g) = mass f * mass g := by
  simp only [mass,outer,Fintype.sum_prod_type,norm_mul,mul_pow,← mul_sum,← sum_mul]

omit [AddCommGroup X] [AddCommGroup Y] in
theorem mass_move (e : X ≃ Y) (he : ∀ x, g (e x)=f x) : mass g = mass f :=
  (Fintype.sum_equiv e _ _ (fun x => by simp [he])).symm

theorem Bound.trivial (p : ℕ) [Fact p.Prime] (f : X → ℂ) : Bound p f (mass f) := by
  intro L _ y hy
  rcases isEmpty_or_nonempty L with h|h
  · obtain ⟨s,_,rfl⟩ := hy
    simp [bracket]
  have e : (1:ℝ) ≤ Fintype.card L := by exact_mod_cast Fintype.card_pos (α:=L)
  exact (cauchy f y).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (mass_nonneg _) e) (mass_nonneg _))

theorem Bound.mono (hf : Bound p f a) (h : a ≤ b) : Bound p f b :=
  fun L _ y hy => (hf L y hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (mass_nonneg _))

theorem Bound.scale (hf : Bound p f a) (c : ℂ) :
    Bound p (c • f) (‖c‖^2*a) := by
  intro L _ y hy
  have e : bracket (c • f) y = conj c * bracket f y := by
    simp [bracket,mul_sum,mul_assoc]
  rw [e,norm_mul,mul_pow,RCLike.norm_conj]
  apply (mul_le_mul_of_nonneg_left (hf L y hy) (sq_nonneg ‖c‖)).trans
  exact le_of_eq (by ring)

theorem Bound.move (hf : Bound p f a) (e : X ≃ Y) (ha : Gauss.Aff e)
    (he : ∀ x, g (e x) = f x) : Bound p g a := by
  rintro L _ y ⟨s,h,e'⟩
  have d : Decomposes (dict p X) L (y ∘ e) := by
    refine ⟨fun i => s i ∘ e,fun i => Gauss.Form.pull (h i) ha,?_⟩
    funext x
    simp [← e']
  have k := hf L _ d
  rw [← mass_move (f:=y ∘ e) e (g:=y) (fun _ => rfl)] at k
  have eq : bracket f (y ∘ e)=bracket g y :=
    Fintype.sum_equiv e _ _ (fun x => by simp [he])
  rwa [eq] at k

theorem Bound.left (hg : Bound p g b) (hb : 0 ≤ b) (f : X → ℂ) :
    Bound p (outer f g) (mass f * b) := by
  rintro L _ y ⟨s,h,e⟩
  let v (x : X) (z : Y) := y (x,z)
  have d (x : X) : Decomposes (dict p Y) L (v x) := by
    refine ⟨fun i z => s i (x,z),fun i =>
      Gauss.Form.pull (h i) (a:=fun z => (x,z)) (by intro t u; simp),?_⟩
    funext z
    simp [v,← e]
  have q := weighted_square (fun x => conj (f x)*bracket g (v x))
    (fun x => ‖f x‖^2) (fun x => (Fintype.card L : ℝ)*b*mass (v x))
    (fun _ => sq_nonneg _) (fun _ => mul_nonneg (by positivity) (mass_nonneg _))
    (fun x => by
      rw [norm_mul,mul_pow,RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (hg L _ (d x)) (sq_nonneg _))
  have ey : (∑ x, mass (v x)) = mass y := by simp only [v,mass,Fintype.sum_prod_type]
  have eu : (∑ x, conj (f x)*bracket g (v x)) = bracket (outer f g) y := by
    simp only [v,bracket,outer,Fintype.sum_prod_type,map_mul,mul_sum,mul_assoc]
  rw [eu,← Finset.mul_sum,ey] at q
  exact q.trans (le_of_eq (by unfold mass; ring))

end
end Fidelity
#print axioms Fidelity.Bound.left
