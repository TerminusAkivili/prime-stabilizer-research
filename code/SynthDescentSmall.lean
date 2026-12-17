import SynthBatch
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
    [AddCommGroup Z] [Fintype Z] {f g : X → ℂ} {A : Op X Y} {B : Op Y Z}
    {u : Label X}
open Postselect (Triple cubic)
open RegisterPath (normal normal_sq normal_ne)
open Planar (cubicUnit unit_cubic)
variable {s : Bench p} {I J : Type} [Fintype I] [Fintype J]
    {F : s.Θ → I → Op X Y} {G : s.Θ → J → Op Y Z}

theorem clear_level (s : Bench p) (h : SmallPrime p) (d : Elementary p X)
    (g : ∀ x,f x∈whole p) (v : bracket f f=(p:ℂ)^(n+1)) (b : (dirty p f).card≤k) :
    ∃ T : Op X X,Step s T ∧ (∀ i,Divisible p (T f i)) ∧
      ∀ y,f y=0 → T (point y)=point y := by
  induction k generalizing f with
  | zero =>
    refine ⟨_,Step.id s X,fun i => ?_,fun y _ => rfl⟩
    by_contra r
    exact (Nat.not_lt_of_ge b) (card_pos.mpr ⟨i,mem_dirty.mpr r⟩)
  | succ k ih =>
    by_cases m : (dirty p f).Nonempty
    · obtain ⟨T,r,u,a,l⟩ := shrink s h d g v m
      obtain ⟨U,q,e,t⟩ := ih u ((r.iso f f).trans v) (by omega)
      refine ⟨_,r.then_do q,e,fun y z => ?_⟩
      rw [LinearMap.comp_apply,l y z,t]
      rw [← first_point y (T f),← l y z,r.iso,first_point,z]
    refine ⟨_,Step.id s X,fun i => ?_,fun y _ => rfl⟩
    by_contra r;exact m ⟨i,mem_dirty.mpr r⟩

theorem lower_level (s : Bench p) (h : SmallPrime p) (d : Elementary p X)
    (u : mass f=1) (g : ∀ x,(piFac p^(n+1) • f) x∈whole p) :
    ∃ T : Op X X,Step s T ∧ (∀ i,(piFac p^n • T f) i∈whole p) ∧
      ∀ y,f y=0 → T (point y)=point y := by
  obtain ⟨T,r,e,b⟩ := clear_level s h d g (numerator_gram h u (n+1)) le_rfl
  refine ⟨T,r,fun i => ?_,fun y z => b y (by simp [z])⟩
  obtain ⟨w,t,l⟩ := e i
  rw [map_smul,Pi.smul_apply,smul_eq_mul,pow_succ',mul_assoc] at l
  change piFac p^n*T f i∈whole p
  rwa [mul_left_cancel₀ (pi_ne p) l]

omit [AddCommGroup X] in
theorem last_coordinate (h : SmallPrime p) (g : ∀ x,f x∈whole p) (u : mass f=1) :
    ∃ x,Signed p (f x) ∧ f=f x • point x := by
  choose m a using fun i => whole_norm h (g i)
  have v : ∑ i,m i=1 := by
    have b : ((∑ i,m i:ℕ):ℂ)=1 := by
      rw [Nat.cast_sum]
      simp only [← a]
      exact (bracket_self f).trans (by rw [u,Complex.ofReal_one])
    exact_mod_cast b
  obtain ⟨x,t⟩ := Function.ne_iff.mp (nz u)
  change f x≠0 at t
  have q : m x≠0 := by
    intro b
    have r := a x
    simp [b,t] at r
  have y := single_le_sum (f:=m) (fun _ _ => Nat.zero_le _) (mem_univ x)
  have r : m x=1 := by omega
  have w : ∑ i∈univ.erase x,m i=0 := by
    have l := add_sum_erase univ m (mem_univ x)
    omega
  refine ⟨x,signed_of_norm h (g x) ((a x).trans (by simp [r])),?_⟩
  funext j
  by_cases e : j=x
  · simp [point,e]
  have b := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp w j
    (mem_erase.mpr ⟨e,mem_univ j⟩)
  have t := a j
  simpa [point,e,b] using t

theorem end_step (s : Bench p) (h : SmallPrime p) (d : Elementary p X)
    (u : mass f=1) (g : ∀ i,f i∈whole p) (x : X) : Sends s f x := by
  obtain ⟨y,l,k⟩ := last_coordinate h g u
  let b (i : X) := if i=y then conj (f y) else 1
  have m (i) : Signed p (b i) := by
    unfold b;split;exact l.star;exact Signed.one _
  have r := (phase_step s d h m).then_do (Step.move s d (Equiv.swap y x))
  refine ⟨_,r,?_,fun i ne z => ?_⟩
  · have w : diag b f=point y := by
      calc
        _ = diag b (f y • point y) := congrArg (diag b) k
        _ = _ := by
          rw [map_smul,diag_point,smul_smul,mul_comm (f y),show b y=conj (f y) by simp [b],
            l.inv,one_smul]
    rw [LinearMap.comp_apply,w,push_point,Equiv.swap_apply_left]
  have a : i≠y := by
    rintro rfl
    have b := l.inv;rw [z,mul_zero] at b;exact zero_ne_one b
  rw [LinearMap.comp_apply,diag_point,show b i=1 from if_neg a,one_smul,push_point,
    Equiv.swap_apply_of_ne_of_ne a ne]

end
end Synthesis
#print axioms Synthesis.clear_level
#print axioms Synthesis.lower_level
#print axioms Synthesis.end_step
