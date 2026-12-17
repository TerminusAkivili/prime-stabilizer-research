import AbelTV
import CompositeTransfer
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Real Descent
variable {I J : Type}

def prob {X I : Type} [Fintype X] (s : X → I) (f : X → ℂ) (i : I) := mass (clip s i f)

omit [AddCommGroup X] in
theorem prob_sum (s : X → I) (f : X → ℂ) (i : I) :
    prob s f i = ∑ x,if s x=i then ‖f x‖^2 else 0 := by
  apply sum_congr rfl
  intro x _
  by_cases h : s x=i <;> simp [clip,h]

omit [AddCommGroup X] in
theorem prob_total [Fintype I] (s : X → I) (f : X → ℂ) : ∑ i, prob s f i=mass f :=
  (clip_total s).total f

def law {X I : Type} [Fintype X] [Fintype I] (s : X → I) {f : X → ℂ} (hf : mass f=1) :
    Law := ⟨I,prob s f,fun _ => mass_nonneg _,(prob_total _ _).trans hf⟩

omit [AddCommGroup X] in
theorem prob_scale (s : X → I) (c : ℂ) (f : X → ℂ) (i : I) :
    prob s (c • f) i = ‖c‖^2 * prob s f i := by rw [prob,prob,map_smul,mass_scale]

omit [AddCommGroup X] in
theorem prob_err (hf : mass f=1) (hg : mass g=1) (s : X → I) (i : I) :
    |prob s f i-prob s g i| ≤ √(1-‖bracket f g‖^2) := by
  rw [prob_sum,prob_sum]
  exact event_error hf hg (fun x => s x=i)

omit [AddCommGroup X] in
theorem prob_nz {s : X → I} {i : I} (h : 0<prob s f i) : ∃ x, s x=i ∧ f x≠0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp (mt (mass_zero _).mpr h.ne')
  by_cases e : s x=i
  · exact ⟨x,e,by simpa [clip,e] using hx⟩
  · simp [clip,e] at hx

omit [Fintype Y] in
theorem Ray.prob_move (h : Ray f) (s : X →+ Y) {i j : Y} (hi : 0<prob s f i)
    (hj : 0<prob s f j) (k : Y) : prob s f (k+(j-i))=prob s f k := by
  obtain ⟨x,rfl,hx⟩ := prob_nz hi
  obtain ⟨y,rfl,hy⟩ := prob_nz hj
  obtain ⟨u,⟨a,_,e⟩,t⟩ := h.diff hx hy
  change u.1=y-x at t
  have m (z : X) : ‖f (z+u.1)‖^2=‖f z‖^2 := by
    have w := congrArg (fun c : ℂ => ‖c‖^2) (congrFun e z)
    simpa [shift,norm_mul,mul_pow,eigen_unit h.1 e] using w
  rw [prob_sum,prob_sum,← map_sub,← t]
  symm
  apply Fintype.sum_equiv (Equiv.addRight u.1)
  intro z
  simp [m]

omit [Fintype Y] in
theorem Ray.prob_flat (h : Ray f) (s : X →+ Y) {i j : Y} (hi : 0<prob s f i)
    (hj : 0<prob s f j) : prob s f i=prob s f j := by
  simpa [add_sub_cancel] using h.prob_move s hj hi j

omit [Fintype Y] in
theorem Ray.prob_affine (h : Ray f) (s : X →+ Y) {i j k : Y}
    (hj : 0<prob s f j) (hk : 0<prob s f k) :
    prob s f (i+j-k)=prob s f i := by
  rw [add_sub_assoc]
  exact h.prob_move s hk hj i

end
end AbelPauli
#print axioms AbelPauli.Ray.prob_affine
#print axioms AbelPauli.prob_err
