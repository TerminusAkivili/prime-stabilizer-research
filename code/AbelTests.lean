import AbelLineTests
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Real Sector Descent
variable {n p b d : ℕ} {a γ : ℝ} {s : X →+ Y}

set_option maxHeartbeats 800000 in
theorem make_tests (hd : 2≤d) (hg : 0<γ) (hp : 0<p) (h : Reading s n p b)
    (hx : ∀ x:X,d • x=0) (hf : mass f=1) (ha : 0<a)
    {i : Y} (hi : 2*a≤prob s f i)
    (U : Family) (v : U.S) (ed : U.dist v=dist f) (er : U.rate v=rate d γ f) :
    Nonempty (Sections U (family hd hg n (allowance p b a)) v (law s hf) i a (overhead γ)) := by
  have hi' : a≤prob s f i := by linarith
  choose r hr tr using line_sample hd hg hp h hx hf hi'
  obtain ⟨w,hw,lw⟩ := span_sample hd hg hp h hx hf ha hi'
  obtain ⟨z,hz⟩ := Tri.bases h i
  let K := allowance p b a
  let G := copies 3 f
  let Q (j : Y) := portion (Tri.A s i j) (z j) G
  let W (j : Y) := prob s f i^2 * prob s f j
  let R (j : Y) := prob s f (i+i-j) * prob s f j^2
  have t (x : Fin 3 → X) : d • x=0 := funext (fun j => hx (x j))
  have bound (j : Y) : Fintype.card (multiples n (Tri.A s i j).ker) ≤ K :=
    (Tri.size s i j h hp).trans (by unfold K allowance;omega)
  let P (j : Y) := sectionSample (Tri.A s i j) (z j) G t (bound j)
  let T : Finset Y := retain (tail (law s hf) a) id
  refine ⟨⟨r,fun j _ => by rw [er]; exact hr j,fun j _ δ _ => tr j δ,
    id,Function.injective_id,P,W,Q,R,?_,?_,?_,?_,w,by rw [er];exact hw,by rw [ed];exact lw⟩⟩
  · intro j _
    refine ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hi' 2) (mass_nonneg _),
      Tri.lower i z j (hz j) f,mul_nonneg (mass_nonneg _) (sq_nonneg _),?_⟩
    exact mul_le_of_le_one_left (sq_nonneg _) (prob_le_one s hf _)
  · exact (sum_le_sum_of_subset_of_nonneg (f:=Q) (subset_univ T)
      (fun _ _ _ => mass_nonneg _)).trans (Tri.total_portion i z hz hf)
  · rw [er]
    have e (j : Y) : 0 ≤ Q j*rate d γ (P j).f :=
      mul_nonneg (mass_nonneg _) (rate_nn d hg (P j).unit)
    refine (sum_le_sum_of_subset_of_nonneg (f:=fun j => Q j*rate d γ (P j).f) (subset_univ T)
      (fun j _ _ => e j)).trans ?_
    exact (Tri.mean (d:=d) h i z hz hg hf).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (fee_pos hg).le) (rate_nn d hg hf))
  intro j _ δ _ e
  exact Tri.local_plane i z j (hz j) f e

end
end AbelPauli
#print axioms AbelPauli.make_tests
