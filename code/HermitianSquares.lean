import SplitOrder
open Finset ComplexConjugate
namespace SplitSquares
noncomputable section
variable {X I : Type} [Fintype X] [Fintype I] {p : ℕ}
variable {S : Subring (X → ℂ)} {D : Subring ℝ}

variable (E : Chart D S I) [DecidableEq I]

theorem room (d : Local D p) (g : X → ℂ) (pos : ∀ i, 0 < (g i).re) :
    ∃ r ∈ D, 0 < r ∧ ∀ i, 0 < ((g-r • pad E) i).re := by
  let U := ⋂ i, {r : ℝ | 0 < ((g-r • pad E) i).re}
  have op : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt continuous_const (by fun_prop)
  have z : (0:ℝ) ∈ U := by
    rw [Set.mem_iInter]
    intro i
    change 0 < ((g-(0:ℝ) • pad E) i).re
    simpa using pos i
  obtain ⟨ε,he,ball⟩ := Metric.isOpen_iff.mp op 0 z
  obtain ⟨r,hr,lo,hi⟩ := (local_dense d).exists_mem_open
    isOpen_Ioo (Set.nonempty_Ioo.mpr he)
  exact ⟨r,hr,lo,Set.mem_iInter.mp (ball (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos lo]; exact hi))⟩

omit [Fintype X] in
theorem square_root (v : X → ℂ) (h : star v = v) (pos : ∀ i, 0 < (v i).re) :
    ∃ z, sq z = v := by
  refine ⟨fun i => (Real.sqrt (v i).re:ℂ),?_⟩
  funext i
  have e : conj (v i) = v i := congrFun h i
  change conj (Real.sqrt (v i).re:ℂ) * (Real.sqrt (v i).re:ℂ) = _
  rw [Complex.conj_ofReal,← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (pos i).le,
    Complex.conj_eq_iff_re.mp e]

omit [Fintype X] in
theorem real_scale (r : ℝ) (x : X → ℂ) (h : star x = x) :
    star (r • x) = r • x := by
  funext i
  have e : conj (x i) = x i := congrFun h i
  simp [Complex.real_smul,e]

/- An exact certificate over the localized lattice in a split order.
    The real square root is used only to choose a nearby lattice point.
    The residual is repaired by an identity over the original ring. -/
include E in
theorem strict (d : Local D p) (g : X → ℂ) (mem : g ∈ S)
    (sym : star g = g) (pos : ∀ i, 0 < (g i).re) : Squares S g := by
  obtain ⟨r,hr,rp,small⟩ := room E d g pos
  have real : star (g-r • pad E)=g-r • pad E := by
    rw [star_sub,sym,real_scale r _ (real_pad E)]
  obtain ⟨z,hz⟩ := square_root _ real small
  let F (u : X → ℂ) := (g-r • pad E)-sq u
  let U := {u | (∑ i, |E.coord (E.half * F u) i|) < r}
  have op : IsOpen U := by
    apply isOpen_lt _ continuous_const
    unfold F sq
    fun_prop
  have ok : z ∈ U := by
    change (∑ i, |E.coord (E.half * F z) i|) < r
    simp [F,hz,rp]
  obtain ⟨u,hu,ou⟩ := (order_dense E d).exists_mem_open op ⟨z,ok⟩
  have self : star (F u) = F u := by
    unfold F
    rw [star_sub,real,sq,star_mul,star_star]
  have inside : F u ∈ S := S.sub_mem (S.sub_mem mem (scalar_mem E r hr _ (pad_mem E)))
    (S.mul_mem (E.star_mem u hu) hu)
  have h := correct E d r hr (F u) inside self (le_of_lt ou)
  rw [show g = sq u + (r • pad E + F u) by dsimp [F]; abel]
  exact Squares.add (Squares.root hu) h

omit [Fintype X] in
theorem list_of_squares {g : X → ℂ} (h : Squares S g) :
    ∃ (J : Type) (_ : Fintype J) (q : J → X → ℂ),
      (∀ j, q j ∈ S) ∧ g = ∑ j, sq (q j) := by
  induction h with
  | @root v h => exact ⟨Unit,inferInstance,fun _ => v,fun _ => h,by simp⟩
  | add _ _ ih jh =>
    obtain ⟨A,fa,v,hv,ev⟩ := ih
    obtain ⟨B,fb,w,hw,ew⟩ := jh
    letI := fa
    letI := fb
    refine ⟨A ⊕ B,inferInstance,Sum.elim v w,?_,?_⟩
    · rintro (i|i)
      · exact hv i
      · exact hw i
    · rw [ev,ew,Fintype.sum_sum_type]
      rfl

end
end SplitSquares
#print axioms SplitSquares.strict

