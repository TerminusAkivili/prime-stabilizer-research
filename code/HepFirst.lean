import HepPrescribed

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

theorem top_available (k : top b₀=true) : available b₀=true := by
  simp only [top,List.contains_iff_mem] at k
  have p : ∀ z∈([(7,0,0),(0,7,0),(0,0,7),(1,2,2),(2,1,2),(2,2,1),(2,2,2)] : List Counts),
      available z=true := by decide +kernel
  exact p _ k

def rates (C : Score → Prop) (f : Reg → ℂ) : Set ℝ :=
  {p | ∃ u,C u ∧ u f=p}

theorem first_form (x y : ℂ) (a : ℕ) :
    adaptiveRate a x y=(if top (letters a) then m3 x y/2 else availableRate a x y) := by
  simp only [adaptiveRate,target,availableRate]
  split_ifs <;> norm_num <;> ring

theorem Question.optimal (h : Question a s t) (n : Normal x y) :
    IsGreatest (rates (Prechosen s t) (input x y)) (availableRate a x y) ∧
    IsGreatest (rates (Feedback s t) (input x y)) (adaptiveRate a x y) := by
  obtain ⟨u,j,b⟩ := h.fixed_witness
  obtain ⟨v,k,r⟩ := h.feedback_witness
  refine ⟨⟨⟨u,j,b _ _ n⟩,?_⟩,⟨⟨v,k,r _ _ n⟩,?_⟩⟩
  · rintro _ ⟨w,e,rfl⟩;exact h.fixed_bound e n
  rintro _ ⟨w,e,rfl⟩;exact h.feedback_bound e n

theorem Question.iff_top (h : Question a s t) (n : Normal x y) (m : ¬Ray (single x y)) :
    m3 x y/2∈rates (Feedback s t) (input x y) ↔ top (letters a)=true := by
  constructor
  · intro k
    have e := (h.optimal n).2.2 k
    by_contra q
    rw [first_form x y,if_neg q,availableRate] at e
    have u := m3_pos n m
    split at e <;> linarith
  intro q
  have w := (h.optimal n).2.1
  rw [first_form,if_pos q] at w;exact w

theorem all_first (k : Axis a) :
    ∃ s t,Question a s t ∧
      (∃ u,Prechosen s t u ∧ ∀ x y,Normal x y → u (input x y)=availableRate a x y) ∧
      (∃ u,Feedback s t u ∧ ∀ x y,Normal x y → u (input x y)=adaptiveRate a x y) ∧
      ∀ ψ : Inp,mass ψ=1 →
        IsGreatest (rates (Prechosen s t) (copies 7 ψ)) (availableRate a (ψ 0) (ψ 1)) ∧
        IsGreatest (rates (Feedback s t) (copies 7 ψ)) (adaptiveRate a (ψ 0) (ψ 1)) ∧
        (¬Ray ψ → (m3 (ψ 0) (ψ 1)/2∈rates (Feedback s t) (copies 7 ψ) ↔ top (letters a)=true)) := by
  obtain ⟨s,t,h⟩ := k.ask
  refine ⟨s,t,h,h.fixed_witness,h.feedback_witness,fun ψ n => ?_⟩
  rw [pair_mass] at n
  rw [← input_of ψ]
  exact ⟨(h.optimal n).1,(h.optimal n).2,fun m => h.iff_top n (by rwa [single_pair])⟩

end

end Heptad
#print axioms Heptad.Question.optimal
#print axioms Heptad.Question.iff_top
#print axioms Heptad.all_first
