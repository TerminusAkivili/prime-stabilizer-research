import HermitianSquares
open Finset ComplexConjugate
namespace SplitSquares
noncomputable section
variable {X I : Type} [Fintype X] [Fintype I] {p : ℕ}
variable {S : Subring (X → ℂ)} {D : Subring ℝ}

def correction (d h l : ℂ) :=
  let t := -h+d*l;
  -(l+conj l+t+conj t+conj t*(1+d)*t)

theorem pointwise (d h : ℂ) (real : conj d = d) (tr : h+conj h=1) :
    ∃ l : ℂ, 0 < (correction d h l).re := by
  by_cases z : d=0
  · refine ⟨-(conj h*h),?_⟩
    have e : correction 0 h (-(conj h*h))=1+conj h*h := by
      simp only [correction,zero_mul,add_zero,map_neg,map_mul,starRingEnd_self_apply]
      linear_combination tr
    rw [z,e,← Complex.normSq_eq_conj_mul_self,Complex.add_re,Complex.ofReal_re,Complex.one_re]
    linarith [Complex.normSq_nonneg h]
  · refine ⟨(d*h-1)/d^2,?_⟩
    have e : correction d h ((d*h-1)/d^2)=(conj d*d)⁻¹ := by
      simp only [correction,map_add,map_mul,map_div₀,map_pow,map_sub,map_one,map_neg,real]
      have c : conj h = 1-h := by linear_combination tr
      rw [c]
      field_simp
      ring
    rw [e,← Complex.normSq_eq_conj_mul_self,← Complex.ofReal_inv,Complex.ofReal_re]
    exact inv_pos.mpr (Complex.normSq_pos.mpr z)

def T (d h l : X → ℂ) := -h+d*l
def G (d h l : X → ℂ) :=
  let t := T d h l;
  -(l+star l+t+star t+star t*(1+d)*t)

omit [Fintype X] in
theorem g_real (d h l : X → ℂ) (real : star d = d) :
    star (G d h l) = G d h l := by
  simp only [G,star_neg,star_add,star_mul,star_one,star_star,real]
  ring

variable (E : Chart D S I)
include E

theorem choose_correction (loc : Local D p) (d : X → ℂ) (real : star d = d) :
    ∃ l ∈ S, ∀ i, 0 < (G d E.half l i).re := by
  let U := ⋂ i, {l : X → ℂ | 0 < (G d E.half l i).re}
  have op : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt continuous_const
    unfold G T
    fun_prop
  choose l hl using (fun i => pointwise (d i) (E.half i) (congrFun real i) (congrFun E.trace i))
  have ok : l ∈ U := Set.mem_iInter.mpr (fun i => hl i)
  obtain ⟨v,hv,hit⟩ := (order_dense E loc).exists_mem_open op ⟨l,ok⟩
  exact ⟨v,hv,Set.mem_iInter.mp hit⟩

theorem correction_squares (loc : Local D p) (d : X → ℂ) (hd : d ∈ S) (real : star d=d) :
    ∃ l ∈ S, Squares S (G d E.half l) := by
  classical
  obtain ⟨l,hl,pos⟩ := choose_correction E loc d real
  have t : T d E.half l ∈ S := S.add_mem (S.neg_mem E.integral) (S.mul_mem hd hl)
  have g : G d E.half l ∈ S := S.neg_mem (S.add_mem
    (S.add_mem (S.add_mem (S.add_mem hl (E.star_mem _ hl)) t) (E.star_mem _ t))
    (S.mul_mem (S.mul_mem (E.star_mem _ t) (S.add_mem S.one_mem hd)) t))
  exact ⟨l,hl,strict E loc _ g (g_real _ _ _ real) pos⟩

end
end SplitSquares
#print axioms SplitSquares.correction_squares

