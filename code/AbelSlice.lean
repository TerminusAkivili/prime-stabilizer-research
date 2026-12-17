import AbelLaw
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

variable {d : ℕ} {γ : ℝ} (A : X →+ Y) (z : X)

def piece := pull A.ker.subtype z
def portion (f : X → ℂ) := mass (piece A z f)

omit [Fintype Y] in
theorem padded (x : X) (f : X → ℂ) :
    push A.ker.subtype z (piece A z f) x = if A x=A z then f x else 0 := by
  rw [piece,push_pull _ _ Subtype.val_injective]
  have t : (∃ y : A.ker, x=z+y.val) ↔ A x=A z := by
    constructor
    · rintro ⟨y,rfl⟩;rw [map_add,show A y.val=0 from y.property,add_zero]
    intro k
    exact ⟨⟨x-z,by rw [AddMonoidHom.mem_ker,map_sub,k,sub_self]⟩,by change x=z+(x-z);abel⟩
  simp only [AddSubgroup.subtype_apply,t]

omit [Fintype Y] in
theorem portion_eq (f : X → ℂ) : portion A z f=prob A f (A z) := by
  have h : push A.ker.subtype z (piece A z f)=clip A (A z) f := funext fun x => padded A z x f
  rw [portion,← push_mass A.ker.subtype z Subtype.val_injective,h];rfl

omit [AddCommGroup X] [AddCommGroup Y] in
theorem prob_le_one (s : X → Y) (hf : mass f=1) (y : Y) : prob s f y ≤ 1 :=
  (single_le_sum (f:=prob s f) (fun _ _ => mass_nonneg _) (mem_univ y)).trans_eq
    ((prob_total _ _).trans hf)

theorem portion_le (hf : mass f=1) : portion A z f ≤ 1 := by
  rw [portion_eq]; exact prob_le_one _ hf _

omit [Fintype X] [Fintype Y] in
theorem choose_base (h : Function.Surjective A) :
    ∃ u : Y → X, (∀ i,A (u i)=i) ∧ u (A z)=z := by
  choose v hv using h
  refine ⟨fun y => if y=A z then z else v y,?_,if_pos rfl⟩
  intro i;by_cases t : i=A z
  · simp [t]
  simp [t,hv]

theorem piece_cost (onto : Function.Surjective A) (hg : 0<γ) (hf : mass f=1) :
    portion A z f * rate d γ (pure (piece A z f)) ≤ fee γ * rate d γ f := by
  obtain ⟨v,hv,k⟩ := choose_base A z onto
  let D := Channel.split A v hv
  have low : ∀ i ∈ univ,0≤D.prob f i * rate d γ (D.out f i) :=
    fun i _ => mul_nonneg (mass_nonneg _) (rate_nn d hg (D.out_mass _ _))
  have t := (single_le_sum low (mem_univ (A z))).trans (D.rate_mean d hg hf)
  change portion A (v (A z)) f * rate d γ (pure (piece A (v (A z)) f)) ≤ _ at t
  rwa [k] at t

theorem piece_close (hf : mass f=1) :
    dist f ≤ 1-portion A z f+dist (pure (piece A z f)) := by
  let v := piece A z f
  obtain ⟨g,hg,hu,e⟩ := (attained (pure v)).1
  have inj : Function.Injective A.ker.subtype := Subtype.val_injective
  have one : mass (push A.ker.subtype z g)=1 := (push_mass _ _ inj _).trans hu
  have b := best_bound f ((push_safe _ z).on_vec hg (nz one))
  rw [one,mul_one,push_adj] at b
  change ‖bracket v g‖^2 ≤ best f at b
  conv_lhs at b => arg 1;arg 1;arg 1;rw [← pure_same v]
  rw [bracket_scale_left,norm_mul,mul_pow,RCLike.norm_conj,Weyl.amp_sq,e] at b
  have w := mul_nonneg (sub_nonneg.mpr (portion_le A z hf))
    (dist_range (pure_mass v)).1
  change dist f ≤ 1-mass v+dist (pure v)
  change 0≤(1-mass v)*dist (pure v) at w
  unfold dist at *
  linarith

end
end AbelPauli
#print axioms AbelPauli.piece_close
#print axioms AbelPauli.piece_cost
