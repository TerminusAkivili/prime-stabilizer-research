import HepArms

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

theorem real_arm (i : Arm) : ∃ t,Fits t (armG i) ∧ Ready t := by
  obtain ⟨h,k,n,_⟩ := arm_data i
  have g : Listed (listAt (bank i).1) := at_mem _ h
  obtain ⟨s,a⟩ := g.index.present.real
  simp only [aligns,SevenPaths.sameSet,Bool.and_eq_true,List.all_eq_true,
    List.contains_iff_mem] at k
  obtain ⟨π,p⟩ := realize_perm k.1
  rw [p] at k
  obtain ⟨t,e⟩ := moved π s
  refine ⟨t,⟨n,fun b => ?_⟩,e.ready (g.ready a)⟩
  rw [← (e.fits a).mem]
  exact ⟨k.2.2 b,k.2.1 b⟩

theorem real_opening {i : Arm} (h : Fits t (armG i)) :
    ∃ s,Fits s (opening i) ∧ Inside s t := by
  obtain ⟨k,_,d,b,r,_⟩ := opening_data i
  have e : Present (opening i) := by
    refine ⟨k,fun _ p => h.bound _ (b _ p),nd_lab d,?_⟩
    intro a ha c hc
    have w := h.group.abelian a (b _ ha) c (b _ hc)
    exact ⟨_,r _ ha _ hc,lab_mul w,signed_mul w⟩
  obtain ⟨s,j⟩ := e.real
  exact ⟨s,j,(j.sub h).mpr fun {_} e => b _ e⟩

theorem Fits.erase (h : Fits s l) (j : Fits t m)
    (e : l.map (·%16384)=m.map (·%16384)) : s.group=t.group := by
  have k {s t : Code Reg} {l m : Labels} (h : Fits s l) (j : Fits t m)
      (e : l.map (·%16384)=m.map (·%16384)) : s.group≤t.group := by
    intro u p
    obtain ⟨x,k,rfl⟩ := (h.onto u).mp p
    have q : x%16384∈m.map (·%16384) := e ▸ List.mem_map_of_mem k
    obtain ⟨a,ha,w⟩ := List.mem_map.mp q
    exact (j.onto _).mpr ⟨_,ha,lab_eq.mpr w⟩
  exact le_antisymm (k h j e) (k (s:=t) (t:=s) j h e.symm)

theorem first_pair {S : Arm → Code Reg} (h : ∀ i,Fits (S i) (opening i)) :
    ∃ K,Resolution K S ∧ Schedule 2 (fun i => (S i).proj) ∧ Fintype.card K=4 := by
  let o := (false,false)
  have e (i) : (S i).group=(S o).group :=
    (h i).erase (h o) ((opening_data _).2.2.2.2.2.trans (opening_data o).2.2.2.2.2.symm)
  have d : Function.Injective S := by
    intro i j p;apply opening_eq
    intro a w;rw [(h j).mem,← p];exact (h i).signed w
  have c : Fintype.card (S o).group=4 := (h o).length.symm.trans (opening_data o).2.1
  have r := resolve_codes (S o).sign.iso e d (by simp [Arm,c])
  exact ⟨_,r.1,r.2,c⟩

end

end Heptad
#print axioms Heptad.real_arm
#print axioms Heptad.real_opening
#print axioms Heptad.first_pair
