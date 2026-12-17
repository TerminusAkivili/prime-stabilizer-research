import DecoderPairs

/- An input label appears in exactly a 1/p fraction of directions,
except for a pure clock on the first register (never), or the zero
label (always). -/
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


def test (z : Axis p X) (i : Dir p X) :=
  2*i.2.1*z.1.1 + i.2.2 (z.1.2-z.1.1 • i.1) - z.2.2 i.1 - z.2.1

omit [Fintype X] in
theorem translates (odd : (2:F)≠0) (z : Axis p X)
    (nz : z.1.1≠0 ∨ z.1.2≠0 ∨ z.2.2≠0) (a : F) :
    ∃ d : Dir p X, ∀ i, test z (i+d)=test z i + a := by
  by_cases ht : z.1.1=0
  · by_cases hx : z.1.2=0
    · have hl := (nz.resolve_left (not_not.mpr ht)).resolve_left (not_not.mpr hx)
      obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp hl
      change z.2.2 v ≠ 0 at hv
      refine ⟨(- (a/z.2.2 v) • v,0,0),fun i => ?_⟩
      simp [test,ht,hx]
      field_simp
      ring
    obtain ⟨l,h,_⟩ := Submodule.exists_le_ker_of_notMem
      (show z.1.2 ∉ (⊥ : Submodule F X) from hx)
    refine ⟨(0,0,(a/l z.1.2) • l),fun i => ?_⟩
    simp [test,ht,div_mul_cancel₀ _ h]
    ring
  refine ⟨(0,a/(2*z.1.1),0),fun i => ?_⟩
  simp [test]
  field_simp
  ring

theorem count_test (odd : (2:F)≠0) {z : Axis p X} (hz : z≠0) (w : ℝ) (hw : 0 ≤ w) :
    (p:ℝ)*(∑ i, if test z i=0 then w else 0) ≤ (Fintype.card (Dir p X):ℝ)*w := by
  by_cases nz : z.1.1≠0 ∨ z.1.2≠0 ∨ z.2.2≠0
  · have e (a : F) : (∑ i, if test z i=a then w else 0) =
        ∑ i, if test z i=0 then w else 0 := by
      obtain ⟨d,hd⟩ := translates odd z nz a
      rw [← Equiv.sum_comp (Equiv.addRight d) (fun i => if test z i=a then w else 0)]
      simp [hd]
    have t := sum_congr (s₁:=univ) rfl (fun a _ => e a)
    rw [sum_comm] at t
    exact le_of_eq (by simpa [ZMod.card] using t.symm)
  push Not at nz
  obtain ⟨ht,hx,hl⟩ := nz
  have hA : z.2.1≠0 := by
    intro h
    exact hz (Prod.ext (Prod.ext ht hx) (Prod.ext h hl))
  simp [test,ht,hx,hl,hA]
  positivity

omit [Fintype X] in
theorem occurs (i : Dir p X) (u : Label p X) (t : F) :
    test (includeLabel i u t) i = 0 := by simp [includeLabel,test]

theorem support (i : Dir p X) (w : Axis p X → ℝ) :
    (∑ u, ∑ t, w (includeLabel i u t)) = ∑ z, if test z i=0 then w z else 0 := by
  rw [← Fintype.sum_prod_type']
  let j (z : Label p X × F) := includeLabel i z.1 z.2
  have inj : Function.Injective j := by
    rintro ⟨u,s⟩ ⟨v,t⟩ h
    have ht : s=t := congrArg (fun z : Axis p X => z.1.1) h
    subst t
    exact Prod.ext (label_inj i s h) rfl
  apply Fintype.sum_of_injective j inj
  · intro z hz
    refine if_neg (fun he => hz ⟨((z.1.2-z.1.1 • i.1,z.2.2-z.1.1 • i.2.2),z.1.1),?_⟩)
    unfold test at he
    simp only [j,includeLabel,sub_add_cancel,add_sub_cancel,sub_eq_zero.mp he]
  · intro u; simp [j,occurs]

theorem diag (odd : (2:F)≠0) (hf : mass f=1) :
    (p:ℝ)*(∑ r, ∑ t, (‖row f r t‖^2)^2) ≤
      Fintype.card (Dir p X)*((p:ℝ)*Fintype.card X*alpha p f + p) := by
  let w (z : Axis p X) := (weight f z)^2
  let N := (Fintype.card (Dir p X):ℝ)
  have e (z : Axis p X) :
      (p:ℝ)*(∑ i, if test z i=0 then w z else 0) ≤
        N*w z + (if z=0 then N*p else 0) := by
    by_cases hz : z=0
    · subst z
      have h := energy_le hf (pack p X 0)
      have hw : w 0 ≤ 1 := by
        exact pow_le_one₀ (sq_nonneg _) h
      have hk : 0 ≤ N := Nat.cast_nonneg _
      have ht : (∑ i, if test (0 : Axis p X) i=0 then w 0 else 0) = N*w 0 := by
        simp [N,test]
      rw [if_pos rfl,ht]
      have q := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hk hw)
        (Nat.cast_nonneg (α:=ℝ) p)
      have : 0 ≤ N*w 0 := mul_nonneg hk (sq_nonneg _)
      linarith
    rw [if_neg hz,add_zero]
    exact count_test odd hz _ (sq_nonneg _)
  have t := sum_le_sum (s:=univ) (fun z _ => e z)
  rw [← Finset.mul_sum,sum_comm,sum_add_distrib,← Finset.mul_sum] at t
  have tot : (∑ z, w z) = (p:ℝ)*Fintype.card X*alpha p f := by
    have hp : 0 < p := (Fact.out : p.Prime).pos
    unfold w weight
    rw [Equiv.sum_comp (pack p X) (fun v => energy f v ^ 2),alpha,Fintype.card_prod,
      ZMod.card,Nat.cast_mul,mul_div_cancel₀ _ (by positivity)]
  simp only [tot,sum_ite_eq',mem_univ,ite_true,← mul_add] at t
  rw [Fintype.sum_prod_type]
  simp only [row_sq]
  exact (le_of_eq (congrArg (fun r : ℝ => (p:ℝ)*r)
    (sum_congr rfl (fun i _ => support i w)))).trans t

end
end Weyl.Decode
#print axioms Weyl.Decode.diag
