import HepAnswers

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

theorem Ready.available (h : Ready s) (k : lab a∈s.group) :
    SevenFirst.available (letters a)=true := by
  obtain ⟨l,q,π,r⟩ := h.charted
  obtain ⟨w,e,f⟩ := (r.onto _).mp k
  obtain ⟨i,j,rfl⟩ := List.mem_map.mp e
  have b := (place_letters π i).symm.trans (letter_eq f)
  exact List.any_eq_true.mpr ⟨l,q,List.any_eq_true.mpr ⟨i,j,beq_iff_eq.mpr b⟩⟩

theorem impossible_branch (n : available (letters a)=false) (e : lab a∈checks A)
    (h : Safe A) (k : Herald A) (x y : ℂ) : A (input x y)=0 := by
  by_contra f
  have w : Useful A := ⟨k,x,y,f⟩
  obtain ⟨s,u,p⟩ := w.ready ⟨h,fun z => f (by rw [z];rfl)⟩
  have q := p.available (a:=a) (u.symm ▸ e)
  rw [q] at n;contradiction

def Prechosen (s t : Code Reg) (a : Score) := Preset 2 (two s t) Herald a

theorem Question.fixed_bound (h : Question a s t) (r : Prechosen s t cost) (n : Normal x y) :
    cost (input x y)≤availableRate a x y := by
  have j := Preset.based r h.read.1 h.read.2
  unfold availableRate;split
  · exact Heptad.fixed_bound (j.weaken fun _ p => p.2) n
  rename_i b
  obtain ⟨I,_,F,D,q,k,g⟩ := j
  rw [g]
  apply le_of_eq;apply sum_eq_zero
  intro i p
  exact (mass_zero _).mpr (impossible_branch (Bool.eq_false_iff.mpr b)
    ((k _ p).1 (h.pos.signed (x:=a) (by simp)).mem) (q.regular.safe i) (k _ p).2 x y)

theorem silent (K : Directions) : Static 2 (Based K Herald) 0 := by
  have e : Listed (listAt 0) := at_mem _ (by decide)
  obtain ⟨s,k⟩ := e.index.present.real
  obtain ⟨A,l,_⟩ := (e.ready k).size.decode.signed
  obtain ⟨_,_,b⟩ := l.postselect (binary 7) (binary 3)
  exact b.none

theorem Question.fixed_witness (h : Question a s t) :
    ∃ b,Prechosen s t b ∧ ∀ x y,Normal x y → b (input x y)=availableRate a x y := by
  by_cases w : available (letters a)=true
  · obtain ⟨c,e,f⟩ := SevenFirstAudit.every _ h.axis.type
    simp only [SevenFirst.checkAll,Bool.and_eq_true] at e
    have z := e.2
    simp only [SevenFirst.fixedTest,w,if_true,Bool.and_eq_true,decide_eq_true_eq] at z
    obtain ⟨⟨⟨b,u⟩,v⟩,m⟩ := z
    obtain ⟨i,p,q⟩ := List.any_eq_true.mp u
    obtain ⟨π,l⟩ := match_lab (beq_iff_eq.mp q)
    have j : Listed (listAt c.i) := at_mem _ b
    obtain ⟨o,g⟩ := (j.index.shift π).present.real
    have y : s.group≤o.group := by
      intro x hx
      rcases (single_group h.pos x).mp hx with rfl|rfl
      · exact o.group.zero_mem
      exact l ▸ (g.signed (List.mem_map_of_mem p)).mem
    obtain ⟨b,k,r⟩ := Heptad.fixed_witness j g y v (f.2.2 w) m
    exact ⟨b,k.start h.read.1,fun x y n => by rw [availableRate,if_pos w,r x y n]⟩
  exact ⟨_,(silent s.group).start h.read.1,fun x y _ => by rw [availableRate,if_neg w];rfl⟩

end

end Heptad
#print axioms Heptad.impossible_branch
#print axioms Heptad.Question.fixed_bound
#print axioms Heptad.Question.fixed_witness
