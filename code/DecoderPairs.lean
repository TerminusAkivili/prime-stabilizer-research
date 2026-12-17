import DecoderRow

/- Two distinct entries in a row determine both the direction
and the logical label. Thus the off-diagonal sum cannot exceed
the unrestricted square of the total input energy. -/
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


def line (i : Dir p X) (t : F) := includeLabel i 0 t

omit [Fintype X] in
theorem difference (i : Dir p X) (u : Label p X) (t h : F) :
    includeLabel i u (t+h)-includeLabel i u t = line i h := by
  simp only [line,includeLabel,Prod.mk_sub_mk,Prod.fst_zero,Prod.snd_zero,
    add_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,map_zero,zero_add,add_zero]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · simp
  · simp
  · simp; ring
  · simp

omit [Fintype X] in
theorem line_inj (odd : (2:F)≠0) {h : F} (hh : h ≠ 0) :
    Function.Injective (fun i : Dir p X => line i h) := by
  rintro ⟨x,b,l⟩ ⟨y,c,k⟩ e
  simp only [line,includeLabel,Prod.fst_zero,Prod.snd_zero,zero_add,add_zero,
    Prod.mk.injEq,map_zero] at e
  have hxy : x=y := smul_right_injective X hh e.1.2
  have hl : l=k := smul_right_injective (Dual p X) hh e.2.2
  subst y; subst k
  have hbc := mul_left_cancel₀ odd (mul_right_cancel₀ hh (sub_left_inj.mp e.2.1))
  rw [hbc]

omit [Fintype X] in
theorem label_inj (i : Dir p X) (t : F) :
    Function.Injective (fun u : Label p X => includeLabel i u t) := by
  intro u v e
  exact Prod.ext (add_right_cancel (congrArg (fun z : Axis p X => z.1.2) e))
    (add_left_cancel (congrArg (fun z : Axis p X => z.2.2) e))

omit [Fintype X] in
theorem pair_inj (odd : (2:F)≠0) (t h : F) (hh : h≠0) :
    Function.Injective (fun z : Dir p X × Label p X =>
      (includeLabel z.1 z.2 t,includeLabel z.1 z.2 (t+h))) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ e
  have di : line i h=line j h := by
    rw [← difference i u t,← difference j v t]
    exact congrArg (fun z => z.2-z.1) e
  have eq := line_inj odd hh di
  subst j
  exact Prod.ext rfl (label_inj i t (congrArg Prod.fst e))

theorem sum_inj {A B : Type} [Fintype A] [Fintype B] (k : A → B) (hk : Function.Injective k)
    (w : B → ℝ) (hw : ∀ b, 0 ≤ w b) : ∑ a, w (k a) ≤ ∑ b, w b := by
  rw [← Finset.sum_image (s:=univ) (f:=w) hk.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hw i)

def weight (f : F × X → ℂ) (v : Axis p X) := energy f (pack p X v)

theorem weight_total (hf : mass f=1) :
    (∑ v, weight f v) = (p:ℝ)*Fintype.card X := by
  unfold weight
  rw [Equiv.sum_comp,total hf,Fintype.card_prod,ZMod.card,Nat.cast_mul]

theorem row_sq (f : F × X → ℂ) (z : Dir p X × Label p X) (t : F) :
    ‖row f z t‖^2 = weight f (includeLabel z.1 z.2 t) := by
  rw [row,norm_mul,AddChar.norm_apply,one_mul]; rfl

theorem pair_bound (odd : (2:F)≠0) (hf : mass f=1) (t h : F) (hh : h≠0) :
    (∑ z, ‖row f z t‖^2 * ‖row f z (t+h)‖^2) ≤ ((p:ℝ)*Fintype.card X)^2 := by
  simp only [row_sq]
  let k (z : Dir p X × Label p X) := (includeLabel z.1 z.2 t,includeLabel z.1 z.2 (t+h))
  have e := sum_inj k (pair_inj odd t h hh)
    (fun z => weight f z.1*weight f z.2)
    (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  apply e.trans
  dsimp only
  rw [Fintype.sum_prod_type,← sum_mul_sum,weight_total hf,← sq]

end
end Weyl.Decode
#print axioms Weyl.Decode.pair_bound
