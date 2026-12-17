import HepStages

namespace Heptad
open Finset RankTransfer ComplexConjugate AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open SevenBits (bit wt pm)
open SevenFlags (Labels phase)
open scoped Classical BigOperators
noncomputable section
variable {n i j a b c d r u v w : ℕ}
variable {x y : ℂ} {ψ : Inp} {f g : Reg → ℂ} {s t : Code Reg}
   {A : Op Reg Out} {l m : Labels}
variable {π τ : Perm}
variable {o z r' : Code Reg} {K H : AddSubgroup (Label Reg)} {Y : Type} [Fintype Y]
   {V : Y → Code Reg} {p : Label Reg}

open SevenFlags (neg atom tokens key full levels parents kernels sumM potential fixedForm)
open SevenFlagData (groups table)
open SevenPaths (part)
open SevenGame (M factor m3)
open SevenAchieve (bound)
variable {G : Labels}

variable {cost : Score} {q : ℕ → Score}
open SevenAchieve (verify verifyAll listAt at_mem Plan)
open SevenPaths (aligns Placed word)
open SevenFirst (letters Counts target types available signed top)
variable {P : Plan} {b₀ : Counts}
open SevenSieve (span)

theorem coaccept (h : s.supports A) (k : t.supports A) (n : A≠0) (e : s.group=t.group) :
    Inside s t := by
  obtain ⟨f,u⟩ : ∃ f,A f≠0 := by by_contra! z;exact n (LinearMap.ext z)
  intro i w
  have p : lab i∈t.group := e ▸ w.mem
  have r := scalar_unique u ((t.acts_on k ⟨_,p⟩ f).symm.trans (s.acts_on h ⟨_,w.mem⟩ f))
  exact ⟨w.1,p,by simpa only [Lift.phase,AddChar.zero_apply,div_one,w.phase] using r⟩

theorem pair_accept (h : Ready s) (k : Ready t) (e : s.group=t.group)
    (d : ¬Inside s t) : Static 2 Herald (fun f => mass (s.proj f)+mass (t.proj f)) := by
  obtain ⟨J,_,F,u,j⟩ := h.size.decode
  have w (i) (n : F i≠0) := (j i n).trans e
  have dis : Disjoint (acceptSet F s) (acceptSet F t) := by
    apply disjoint_left.mpr
    intro i a b
    obtain ⟨q,r⟩ := (accept_mem i).mp a
    exact d (coaccept r ((accept_mem i).mp b).2 q e)
  refine ⟨J,_,F,acceptSet F s ∪ acceptSet F t,u,?_,?_⟩
  · intro i z
    rcases mem_union.mp z with a|a
    · obtain ⟨b,c⟩ := (accept_mem i).mp a
      exact (h.wins _ ⟨u.regular.safe _,b⟩ c (j i b)).1
    obtain ⟨b,c⟩ := (accept_mem i).mp a
    exact (k.wins _ ⟨u.regular.safe _,b⟩ c (w i b)).1
  intro f;dsimp only;rw [sum_union dis,accepted_total u j,accepted_total u w]

variable {T : Arm → Code Reg}
def bothA (T : Arm → Code Reg) (f : Reg → ℂ) :=
  mass ((T (false,false)).proj f) + mass ((T (true,false)).proj f)

def four (T : Arm → Code Reg) (f : Reg → ℂ) := ∑ i,mass ((T i).proj f)

theorem bothA_fixed (w : ∀ i,Fits (T i) (armG i)) (r : ∀ i,Ready (T i)) :
    Static 2 Herald (bothA T) := by
  refine pair_accept (r _) (r _) ((w _).erase (w _) fixed_data.1) ?_
  intro h
  exact fixed_data.2.2 (((w _).sub (w _)).mp h fixed_data.2.1)

theorem four_round (w : ∀ i,Fits (T i) (armG i)) (r : ∀ i,Ready (T i)) :
    OneRound (four T) := by
  choose S a b using fun i => real_opening (w i)
  obtain ⟨K,h,e,n⟩ := first_pair a
  exact ⟨K,S,fun i f => mass ((T i).proj f),h,e,n,fun i => (r i).suffix (b i),fun _ => rfl⟩

theorem all_pay (w : ∀ i,Fits (T i) (armG i)) (r : ∀ i,Ready (T i)) (n : Normal x y) :
    bothA T (input x y)=m3 x y/3 ∧ four T (input x y)=m3 x y/2 := by
  have pay (i) : mass ((T i).proj (input x y))=payout (armM i) x y := by
    rw [(r i).pay (w i),(arm_data _).2.2.2]
  rw [bothA,four,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,pay,SevenGame.invariant _ _ n]
  norm_num [payout,M.q,armM]
  unfold Normal at n
  constructor
  · linear_combination 2 * factor x y * n
  linear_combination 3 * factor x y * n

end

end Heptad
#print axioms Heptad.bothA_fixed
#print axioms Heptad.four_round
#print axioms Heptad.all_pay
