import AbelClocks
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
variable {d n p b : ℕ} {γ δ a t : ℝ}
variable (hd : 2≤d) (hg : 0<γ)

def mainLaw (n p : ℕ) (v : Sample d (p*n) b) := law (baseMap v.X n p) v.unit

def Sample.atState (v : Sample d n b) (g : v.X → ℂ) (h : mass g=1) :
    Sample d n b := ⟨v.X,g,h,v.cap,v.torsion⟩

variable [Fact p.Prime]

theorem step_stop (v : Sample d (p*n) b) (ds : δ<1/4) (t : ℝ) :
    Nonempty (Stopped (family hd hg (p*n) b) (mainLaw n p) v p (fourthCost p)
      (overhead γ) δ t) := by
  let s := baseMap v.X n p
  have h : Reading s n p b := base_read v.cap
  obtain ⟨l⟩ := has_lift (clocks_iso s)
  obtain ⟨R⟩ := l.finite_stop (clocks_p h.torsion) (clocks_iso s) d hg ds t v.unit zero_le_one
  let out (i : R.I) := v.atState (R.out i) (R.unit i)
  refine ⟨⟨R.I,R.pr,out,R.pos,R.sum,R.marked,?_,?_,?_⟩⟩
  · intro j hj
    have x := R.tag j hj
    rw [clock_collision h.onto l (R.unit j)] at x
    exact x
  · have r := R.run
    have e : l.stage v.f 1 = root (family hd hg (p*n) b) (mainLaw n p) v := by
      unfold Lift.stage
      change _ = (⟨1,collision (law s v.unit),1-(1-alpha v.f)⟩ : Stopping.State)
      rw [clock_collision h.onto l v.unit,sub_sub_cancel]
    rw [e,one_mul] at r
    exact r
  exact (R.mean hg).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (show 0≤3*fee γ^2 by positivity)) (rate_nn d hg v.unit))

def step_data (p n b : ℕ) [Fact p.Prime] :
    StepData (family hd hg (p*n) b) (family hd hg n) where
  law := mainLaw n p
  p := p
  C := fourthCost p
  D := overhead γ
  prime := by exact_mod_cast (Fact.out : p.Prime).one_lt
  bound := by unfold fourthCost; positivity
  pos := overhead_pos hg
  sections a ha _ := by
    refine ⟨allowance p b a,?_⟩
    intro v i hi
    change Sample d (p*n) b at v
    exact make_tests hd hg (Fact.out : p.Prime).pos (base_read v.cap)
      v.torsion v.unit ha hi (family hd hg (p*n) b) v rfl rfl
  stop v _ t _ ds _ := step_stop hd hg v ds t

theorem separation (n : ℕ) (hn : 0<n) (b : ℕ) :
    Separated (family hd hg n b) := by
  induction n using Nat.strong_induction_on generalizing b with
  | h n ih =>
    by_cases k : n=1
    · subst n;exact base_case hd hg b
    obtain ⟨q,hq,u⟩ := Nat.exists_prime_and_dvd k
    haveI : Fact q.Prime := ⟨hq⟩
    obtain ⟨m,rfl⟩ := u
    have h : 0<m := Nat.pos_of_mul_pos_left hn
    exact descend (step_data hd hg q m b)
      (ih m (lt_mul_of_one_lt_left h hq.one_lt) h)

end
end AbelPauli
#print axioms AbelPauli.step_stop
#print axioms AbelPauli.step_data
#print axioms AbelPauli.separation
