import HepOptimal
import AbelReorder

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

theorem Question.feedback_iff (h : Question a s t) :
    Feedback s t cost ↔ Adaptive 2 (Based s.group Herald) cost := by
  constructor
  · rintro ⟨u,v,p,q,rfl⟩
    have e : u+v=fun f => ∑ i,two u v i f := by funext f;rw [Fintype.sum_bool];rfl
    rw [e]
    apply Run.step _ (v:=two u v) h.read.2
    intro i
    rw [LinearMap.comp_id]
    cases i
    · exact q.inherit (by rw [t.leg_check,h.line])
    exact p.inherit (by rw [s.leg_check])
  intro k
  refine ⟨fun f => cost (s.proj f),fun f => cost (t.proj f),?_,?_,?_⟩
  · simpa only [LinearMap.id_comp] using Run.prepend k (s:=s) le_rfl
  · simpa only [LinearMap.id_comp] using Run.prepend k (s:=t) h.line.le
  funext f
  rw [Run.decompose k h.read.1 f,Fintype.sum_bool];rfl

def First (K : Directions) (cost : Score) :=
  Adaptive 2 (Based K Herald) cost ∨
    ∃ q,Stream 2 (Based K Herald) (LinearMap.id : Op Reg Reg) q ∧ cost=eventual q

theorem Question.prescribed (h : Question a s t) (k : First s.group cost) (n : Normal x y) :
    cost (input x y)≤adaptiveRate a x y := by
  rcases k with e|⟨_,e,rfl⟩
  · exact h.feedback_bound (h.feedback_iff.mpr e) n
  exact e.bound fun _ r => h.feedback_bound (h.feedback_iff.mpr r) n

theorem Question.available_protocols (h : Question a s t) (w : available (letters a)=true) :
    (∃ c,Prechosen s t c ∧ Universal c ∧ ∀ x y,Normal x y → c (input x y)=m3 x y/3) ∧
    ∃ c,Feedback s t c ∧ Universal c ∧ ∀ x y,Normal x y → c (input x y)=adaptiveRate a x y := by
  obtain ⟨u,k,p⟩ := h.fixed_witness
  obtain ⟨v,j,r⟩ := h.feedback_witness
  simp only [availableRate,w,if_true] at p
  refine ⟨⟨u,k,?_,p⟩,v,j,?_,r⟩
  · intro ψ n q
    rw [pair_mass] at n;rw [← input_of ψ,p _ _ n]
    exact div_pos (m3_pos n (by rwa [single_pair])) (by norm_num)
  intro ψ n q
  rw [pair_mass] at n;rw [← input_of ψ,r _ _ n,first_form,availableRate,if_pos w]
  split <;> exact div_pos (m3_pos n (by rwa [single_pair])) (by norm_num)

theorem Question.first_general (h : Question a s t) (n : Normal x y) :
    IsGreatest (rates (Static 2 (Based s.group Herald)) (input x y)) (availableRate a x y) ∧
    IsGreatest (rates (First s.group) (input x y)) (adaptiveRate a x y) := by
  obtain ⟨u,k,p⟩ := h.fixed_witness
  obtain ⟨v,j,r⟩ := h.feedback_witness
  refine ⟨⟨⟨_,Preset.based k h.read.1 h.read.2,p _ _ n⟩,?_⟩,
    ⟨⟨_,.inl (h.feedback_iff.mp j),r _ _ n⟩,?_⟩⟩
  · rintro _ ⟨_,e,rfl⟩;exact h.fixed_bound (e.start h.read.1) n
  rintro _ ⟨_,e,rfl⟩;exact h.prescribed e n

end

end Heptad
#print axioms Heptad.Question.feedback_iff
#print axioms Heptad.Question.available_protocols
#print axioms Heptad.Question.first_general
