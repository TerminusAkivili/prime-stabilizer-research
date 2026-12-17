import AbelVariance
import AbelLogical
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

/-- Impossible records carry zero logical statistic. -/
def statistic (f : X → ℂ) : ℝ := if f=0 then 0 else alpha (pure f)

theorem Axis.recover {u : Label X} (a : Axis u) (o : Outcome u f g) :
    ∃ x : a.Y, a.encode x (a.decode x f) = g ∧
      mass (a.decode x f)=mass g ∧
      alpha (pure (a.decode x f))=statistic g := by
  obtain ⟨x,e⟩ := clock_decode a.clock (a.tr.outcome o)
  have k : a.encode x (a.decode x f)=g := (congrArg a.tr.map.symm e).trans
    (a.tr.map.symm_apply_apply _)
  have h : mass (a.decode x f)=mass g := (a.isometry x _).symm.trans (congrArg mass k)
  refine ⟨x,k,h,?_⟩
  rw [statistic,if_neg o.nz]
  apply mul_left_cancel₀ (pow_ne_zero 4 (mt (mass_zero g).mp o.nz))
  rw [norm_four,← h,norm_four,← a.logical x,k]

variable {H : AddSubgroup (Label X)} {p : ℕ} [Fact p.Prime]
namespace Draw
variable (hp : ∀ x:H,p • x=0)
variable (l : Lift H) (f : X → ℂ)
open PrimeFourier

theorem observed (i : Draw H) (s : ZMod p) (h : branch hp l f i s≠0) :
    Outcome i.lab f (branch hp l f i s) :=
  (l.restrict i.below).outcome (mode hp i s) h ⟨i.lab,AddSubgroup.mem_zmultiples _⟩ rfl

theorem logical (i : Draw H) (s : ZMod p) :
    branch hp l f i s = 0 ∨
    ∃ a : Axis i.lab, ∃ x : a.Y,
      a.encode x (a.decode x f) = branch hp l f i s ∧
      mass (a.decode x f) = prob hp l f (i,s) ∧
      alpha (pure (a.decode x f))=statistic (branch hp l f i s) ∧
      p * Fintype.card a.site = Fintype.card X := by
  by_cases z : branch hp l f i s=0
  · exact Or.inl z
  have pr : (addOrderOf i.lab).Prime := by rw [prime_order hp];exact Fact.out
  obtain ⟨a⟩ := axis_exists pr
  obtain ⟨x,h,k,t⟩ := a.recover (observed hp l f i s z)
  exact Or.inr ⟨a,x,h,k,t,by rw [← prime_order hp i];exact a.size pr⟩

/-- Lemma 5.3, normalized by the uniform draw on all nonzero labels
and all p eigenvalues. The lift is arbitrary. -/
theorem one_measurement (hf : mass f=1) (hn : p ≤ Fintype.card H) :
    let m := (Fintype.card (SampleSpace H p):ℝ)
    (∑ r, likelihood hp l f r)/m = 1 ∧
    (∑ r, (likelihood hp l f r - 1)^2)/m ≤ (p-1)*l.A f ∧
    (∑ r, likelihood hp l f r ^4 * statistic (branch hp l f r.1 r.2))/m ≤
      alpha f + fourthCost p*l.A f := by
  haveI : Nonempty (Draw H) := Fintype.card_pos_iff.mp (by
    have k : Fintype.card (Draw H)+1=Fintype.card H := count_nz H
    have pp := (Fact.out : p.Prime).two_le;omega)
  intro m
  have hm : 0<m := by unfold m; positivity
  refine ⟨by rw [first hp l f hf];exact div_self hm.ne',
    (div_le_iff₀' hm).mpr (variance hp l f hf),(div_le_iff₀' hm).mpr ?_⟩
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (fourth hp l f hf)
  intro r _
  unfold statistic
  split
  · next e => simp [likelihood,prob,e,mass]
  rfl
end Draw

end
end AbelPauli
#print axioms AbelPauli.Draw.logical
#print axioms AbelPauli.Draw.one_measurement
