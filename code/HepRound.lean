import HepFirst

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
abbrev Arm := Bool × Bool

/-- A fixed continuation following an earlier input-space projector. -/
def Suffix (s : Code Reg) (b : Score) :=
  ∃ (J : Type) (_ : Fintype J) (F : J → Op Reg Out) (D : Finset J),
    Schedule 2 F ∧ (∀ j∈D,Herald ((F j).comp s.proj)) ∧
    ∀ f,b f=∑ j∈D,mass (F j (s.proj f))

def OneRound (b : Score) :=
  ∃ (H : Directions) (s : Arm → Code Reg) (v : Arm → Score),
    Resolution H s ∧ Schedule 2 (fun i => (s i).proj) ∧
    Fintype.card H=4 ∧ (∀ i,Suffix (s i) (v i)) ∧
    ∀ f,b f=∑ i,v i f

theorem Suffix.run (k : Suffix s cost) : Run 2 Herald s.proj cost := by
  obtain ⟨J,_,F,D,h,q,w⟩ := k
  have z : cost=fun f => ∑ j,if j∈D then mass (F j (s.proj f)) else 0 := by
    funext f;rw [w,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [z]
  refine Run.step _ (v:=fun j f => if j∈D then mass (F j (s.proj f)) else 0) h ?_
  intro j
  by_cases e : j∈D
  · simp only [e,if_true];exact .accept _ (q j e)
  simp only [e,if_false];exact .quit _

theorem OneRound.adaptive (k : OneRound cost) : Adaptive 2 Herald cost := by
  obtain ⟨H,s,v,_,r,_,h,e⟩ := k
  rw [funext e]
  exact Run.step _ (v:=v) r (fun i => by rw [LinearMap.comp_id];exact (h i).run)

variable {F : Y → Op Reg Out}

def acceptSet (F : Y → Op Reg Out) (t : Code Reg) :=
  univ.filter fun i => F i≠0 ∧ t.supports (F i)

theorem accept_mem : ∀ i,i∈acceptSet F t ↔ F i≠0 ∧ t.supports (F i) := by
  simp [acceptSet]

theorem accepted_total (h : Schedule 2 F)
    (k : ∀ i,F i≠0 → checks (F i)=t.group) (f : Reg → ℂ) :
    mass (t.proj f)=∑ i∈acceptSet F t,mass (F i f) := by
  rw [← h.regular.balanced.total]
  calc
    _ = ∑ i∈acceptSet F t,mass (F i (t.proj f)) := by
      symm;apply sum_subset (subset_univ _)
      intro i _ n;apply (mass_zero _).mpr
      by_cases z : F i=0
      · rw [z];rfl
      have e := (t.select (k i z).ge).resolve_left
        (fun p => n ((accept_mem _).mpr ⟨z,p⟩))
      change (F i).comp t.proj f=0;rw [e];rfl
    _ = _ := sum_congr rfl fun i hi => by rw [((accept_mem i).mp hi).2]

theorem Ready.suffix (k : Ready t) (e : Inside s t) :
    Suffix s (fun f => mass (t.proj f)) := by
  obtain ⟨J,_,F,h,x⟩ := k.size.decode
  refine ⟨J,_,F,acceptSet F t,h,?_,?_⟩
  · intro j hj
    obtain ⟨n,p⟩ := (accept_mem j).mp hj
    have a : (F j).comp s.proj=F j := LinearMap.ext fun f => by
      rw [LinearMap.comp_apply,← p (s.proj f),inside_iff.mp e,p]
    rw [a]
    exact (k.wins _ ⟨h.regular.safe j,n⟩ p (x _ n)).1
  intro f;rw [← accepted_total h x,inside_iff.mp e]

end

end Heptad
#print axioms Heptad.OneRound.adaptive
#print axioms Heptad.accepted_total
#print axioms Heptad.Ready.suffix
