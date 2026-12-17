import PlanarRisk
open Finset Real RankTransfer Amplification
open scoped BigOperators Classical
namespace Planar
noncomputable section
variable {K E C Z Q X J : Type} {m b : ℕ}
  [Fintype K] [DecidableEq K] [Fintype E] [DecidableEq E] [Zero E]
  [Fintype Z] [Fintype Q] [Fintype X] [Fintype J]
  [Nonempty (Slots K m b)]
  {s : Schedule K E} {G : Machine K E C Z Q X m b}
  {A B l : ℝ}

omit [Fintype Q] in
theorem fixed_cell (aG : Action s G) (ha : 0 ≤ A) (good : s.Balanced B A)
    (hm : 0 < m) (hb : (b:ℝ) = m*B) (l : ℝ)
    (S : C → Pair Q → Finset (Fin m)) (c : C) (q : Pair Q) (e : Pair (Word K E m b)) :
    (𝔼 t, 𝔼 a, sliceMass (waste s G l S c t a e) q) ≤
      (Fintype.card X:ℝ) * (if q.1=q.2 then (if e=(0,0) then 0 else 1)
        else prefactor (Fintype.card (Slots K m b)) (Fintype.card E)^2 *
          tail m A l (S c q).card) := by
  have w := expect_le_expect (s:=univ) (fun t _ => avg_waste aG l S c q t e)
  refine w.trans ?_
  rw [← mul_expect]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  by_cases k : q.1=q.2
  · simp [k]
  · simp only [if_neg k]
    rw [avg_pair]
    exact s.pair ha good hm _ hb _ _ _

variable [AddCommGroup Q]
def viaDiff (U : C → Q → Finset (Fin m)) (c : C) (q : Pair Q) := U c (q.1-q.2)

theorem sum_viaDiff (v P : ℝ) (f : Q → ℝ) :
    (∑ q : Pair Q, if q.1=q.2 then v else P*f (q.1-q.2)) =
      Fintype.card Q * (v+P*∑ k ∈ univ.erase 0, f k) := by
  let g (k : Q) := if k=0 then v else P*f k
  have e (r : Q) : (∑ q : Q, if q=r then v else P*f (q-r)) =
      v+P*∑ k ∈ univ.erase 0, f k := by
    calc
      _ = ∑ q : Q, g (Equiv.subRight r q) := by simp [g,sub_eq_zero]
      _ = ∑ k, g k := Equiv.sum_comp _ _
      _ = _ := by
        rw [← sum_erase_add _ _ (mem_univ 0),add_comm, mul_sum]
        congr 1
        · simp [g]
        · apply sum_congr rfl
          intro k hk
          exact if_neg (mem_erase.mp hk).1
  rw [Fintype.sum_prod_type_right]
  simp only [e,sum_const,nsmul_eq_mul,card_univ]

theorem fixed_word (aG : Action s G) (ha : 0 ≤ A) (good : s.Balanced B A)
    (hm : 0 < m) (hb : (b:ℝ) = m*B) (l : ℝ)
    (U : C → Q → Finset (Fin m)) (c : C) (e : Pair (Word K E m b)) :
    (𝔼 t, 𝔼 a, mass (waste s G l (viaDiff U) c t a e)) ≤
      mass (wire Q X) * ((if e=(0,0) then (0:ℝ) else 1) +
        prefactor (Fintype.card (Slots K m b)) (Fintype.card E)^2 *
        ∑ k ∈ univ.erase 0, tail m A l (U c k).card) := by
  simp only [splitMass,expect_sum_comm]
  apply (sum_le_sum (s:=univ) (fun q _ => fixed_cell aG ha good hm hb l (viaDiff U) c q e)).trans
  simp only [viaDiff,← mul_sum,← splitMass,wire_mass]
  rw [sum_viaDiff _ _ (fun k => tail m A l (U c k).card)]
  exact le_of_eq (by ring)

variable [Nonempty J]
theorem fixed_total (aG : Action s G) (ha : 0 ≤ A) (good : s.Balanced B A)
    (hm : 0 < m) (hb : (b:ℝ) = m*B) (l : ℝ)
    (U : C → Q → Finset (Fin m)) (c : C)
    (T : Phases (Word K E m b) J 0) (y : Word K E m b → ℂ) (hy : y 0 = 1) :
    (𝔼 t, 𝔼 a, 𝔼 j, distanceSq (wire Q X) (side G T y (c,t,a,j) -
      remove s G T y l (viaDiff U) (c,t,a,j))) ≤
      mass (wire Q X) * (mass y^2-1 + mass y^2 *
        (prefactor (Fintype.card (Slots K m b)) (Fintype.card E)^2 *
        ∑ k ∈ univ.erase 0, tail m A l (U c k).card)) := by
  let S := viaDiff U
  let R := prefactor (Fintype.card (Slots K m b)) (Fintype.card E)^2 *
        ∑ k ∈ univ.erase 0, tail m A l (U c k).card
  let z (e : Pair (Word K E m b)) := ‖pairW y e‖^2
  let d (j : Record K C Z J m b) :=
    distanceSq (wire Q X) (side G T y j - remove s G T y l S j)
  have eq (t : Tests K m b) (a : Pair Z) :
      (𝔼 j, d (c,t,a,j)) = ∑ e, z e*mass (waste s G l S c t a e) :=
    mean_subtraction T y _ _ hy (ideal_run aG c t a) (rule s l (S c) t)
  change (𝔼 t, 𝔼 a, 𝔼 j, d (c,t,a,j)) ≤ _
  simp only [eq,expect_sum_comm,← mul_expect]
  refine (sum_le_sum (s:=univ) (fun e _ => mul_le_mul_of_nonneg_left (fixed_word aG ha good hm hb l U c e)
    (show 0 ≤ z e from sq_nonneg _))).trans ?_
  have step (e) : z e * (mass (wire Q X)*((if e=(0,0) then (0:ℝ) else 1)+R)) =
      mass (wire Q X)*(z e*(1+R)-(if e=(0,0) then 1 else 0)) := by
    by_cases h0 : e=(0,0)
    · simp [h0,z,pairW,hy]
    · simp [h0]
      ring
  change (∑ e, z e*(mass (wire Q X)*((if e=(0,0) then 0 else 1)+R))) ≤ _
  simp only [step,← mul_sum,sum_sub_distrib,← sum_mul,sum_ite_eq',mem_univ,if_true]
  rw [show (∑ e, z e) = mass y ^ 2 from pairs_mass y]
  exact le_of_eq (by ring)


theorem rounded_tail (hm : 0 < m) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hh : m*A ≤ m*B+1) (hl : 0 ≤ l) (g : ℕ) :
    tail m B l g ≤ exp l * tail m A l g := by
  have mp : 0 < (m:ℝ) := by positivity
  rw [tail,tail,← exp_add,exp_le_exp]
  by_cases e : g=0
  · simpa [penalty,e]
  have gp : 0 < (g:ℝ) := by positivity
  let t (x : ℝ) := 1 + x / ((g:ℝ)/m)
  have tp (x) (hx : 0 ≤ x) : 0 < t x := by unfold t; positivity
  have h1 : t A / t B ≤ 1 + 1/(g:ℝ) := by
    rw [div_le_iff₀ (tp B hb)]
    unfold t
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hh gp.le]
  have h2 : log (t A)-log (t B) ≤ 1/(g:ℝ) := by
    rw [← log_div (tp A ha).ne' (tp B hb).ne']
    exact (log_le_sub_one_of_pos (div_pos (tp A ha) (tp B hb))).trans (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hl gp.le)
  have h4 : l * (g:ℝ) * (1 / (g:ℝ)) = l := by field_simp
  rw [h4] at h3
  have eq (x : ℝ) : -(m:ℝ) * penalty x l ((g:ℝ)/m) = -(l*g)*log (t x) := by
    change -(m:ℝ) * (l*((g:ℝ)/m)*log (t x)) = _
    field_simp
  rw [eq,eq]
  linarith

/-- Lemma 3.3 for an individual code, including the rounding of the
number of tests. No distribution on the codes appears in the bound. -/
theorem discarded_terms (aG : Action s G) (ha : 0 ≤ A) (hm : 0 < m)
    (hb : b=⌊(m:ℝ)*A⌋₊) (good : s.Balanced ((b:ℝ)/m) ((b:ℝ)/m)) (hl : 0 ≤ l)
    (U : C → Q → Finset (Fin m)) (c : C)
    (T : Phases (Word K E m b) J 0) (y : Word K E m b → ℂ) (hy : y 0 = 1)
    (close : distanceSq y (delta 0) ≤ 1/100) :
    (𝔼 t, 𝔼 a, 𝔼 j, distanceSq (wire Q X) (side G T y (c,t,a,j) -
      remove s G T y l (viaDiff U) (c,t,a,j))) ≤
      mass (wire Q X) * ((101/100:ℝ)^2-1 + (101/100:ℝ)^2 *
        (prefactor (Fintype.card (Slots K m b)) (Fintype.card E)^2 * exp l *
        ∑ k ∈ univ.erase 0, tail m A l (U c k).card)) := by
  have eq : (b:ℝ)=m*((b:ℝ)/m) := by field_simp
  have hh : m*A ≤ m*((b:ℝ)/m)+1 := by
    rw [← eq,hb]
    exact (Nat.lt_floor_add_one _).le
  have hy' : mass y^2 ≤ (101/100:ℝ)^2 := by
    apply pow_le_pow_left₀ (mass_nonneg _)
    rw [pivot_mass y hy]
    linarith
  refine (fixed_total aG (by positivity) good hm eq l U c T y hy).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg _)
  refine add_le_add (sub_le_sub_right hy' _) (mul_le_mul hy' ?_ ?_ (sq_nonneg _))
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [mul_sum]
    exact sum_le_sum (fun k _ => rounded_tail hm ha (by positivity) hh hl _)
  · exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => (exp_pos _).le)

end
end Planar
#print axioms Planar.discarded_terms
