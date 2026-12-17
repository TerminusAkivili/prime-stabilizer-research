import DecoderIncidence
open Finset RankTransfer RegisterPath ComplexConjugate Fidelity
open scoped Classical
namespace Weyl.Decode
noncomputable section
attribute [local instance] Gauss.dualFinite
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [Fintype X]
    {f : ZMod p × X → ℂ}
open PrimeFourier

abbrev Record (p : ℕ) [Fact p.Prime] (X : Type) [AddCommGroup X] [Module (ZMod p) X] :=
  Dir p X × ZMod p

def density (f : F × X → ℂ) (z : Record p X) := (p:ℝ)*mass (out z.1 z.2 f)

theorem density_bounds (hf : mass f=1) (z : Record p X) :
    0 ≤ density f z ∧ density f z ≤ p := by
  have e := single_le_sum (f:=fun b => mass (out z.1 b f))
    (fun _ _ => mass_nonneg _) (mem_univ z.2)
  rw [out_total,hf] at e
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (mass_nonneg _),
    mul_le_of_le_one_right (Nat.cast_nonneg _) e⟩

theorem zero_coeff (f : X → ℂ) : coeff f (0 : Label p X) = (mass f:ℂ) := by
  have e : shift (0 : Label p X) f = f := by funext x; simp [shift]
  rw [coeff,e,bracket_self]

theorem zero_row (hf : mass f=1) (i : Dir p X) : row f (i,0) 0 = 1 := by
  have e : pack p X (includeLabel i 0 0) = 0 := by
    apply Prod.ext
    · simp [pack,includeLabel]
    · apply LinearMap.ext; intro z; simp [pack,includeLabel]
  simp only [row,e,zero_coeff,hf,phase]
  simp

theorem variance_dir (hf : mass f=1) (i : Dir p X) :
    ∑ b, (density f (i,b)-1)^2 =
      (p:ℝ)*∑ t, if t=0 then 0 else weight f (line i t) := by
  let v (t : F) := row f (i,0) t - (if t=0 then 1 else 0)
  have e (b : F) : four χ v b = ((density f (i,b)-1:ℝ):ℂ) := by
    have h : four χ v b = four χ (row f (i,0)) b-1 := by
      simp [four,v,mul_sub,sum_sub_distrib]
    rw [h,← row_eq,zero_coeff,density]
    push_cast; rfl
  have t (x : F) : ‖v x‖^2=if x=0 then 0 else weight f (line i x) := by
    by_cases h : x=0
    · subst x; simp [v,zero_row hf]
    simp only [v,if_neg h,sub_zero,row_sq]; rfl
  have r := Coherent.fourier_energy χ (ZMod.isPrimitive_stdAddChar p)
    id Function.injective_id v
  change (∑ b, ‖four χ v b‖^2) = _ at r
  simpa only [e,Complex.norm_real,Real.norm_eq_abs,sq_abs,t,ZMod.card] using r

theorem variance (odd : (2:F)≠0) (hf : mass f=1) :
    (∑ z : Record p X, (density f z-1)^2)*Fintype.card X ≤
      (Fintype.card (Record p X):ℝ) := by
  let k (z : Dir p X × {t : F // t≠0}) := line z.1 z.2.val
  have inj : Function.Injective k := by
    rintro ⟨i,t⟩ ⟨j,s⟩ h
    have e : t=s := Subtype.ext (congrArg (fun z : Axis p X => z.1.1) h)
    subst s
    exact Prod.ext (line_inj odd t.property h) rfl
  have e := sum_inj k inj (weight f) (fun _ => sq_nonneg _)
  rw [weight_total hf,Fintype.sum_prod_type] at e
  have q (i : Dir p X) : (∑ t, if t=0 then 0 else weight f (line i t)) =
      ∑ t : {t : F // t≠0}, weight f (k (i,t)) := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun t : F => t=0)]
    rw [sum_eq_zero (fun t _ => if_pos t.property),zero_add]
    exact sum_congr rfl (fun t _ => if_neg t.property)
  rw [Fintype.sum_prod_type]
  simp only [variance_dir hf,q,← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg p))
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card X))).trans
  rw [Fintype.card_prod,dir_card,ZMod.card]
  push_cast; exact le_of_eq (by ring)

end
end Weyl.Decode
#print axioms Weyl.Decode.variance
