import HepAxis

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

theorem Fits.atom_key (p : Fits s [0,a]) :
    valueKey s=SevenFirst.signed (letters a) (a/16384) := by
  rw [p.key,List.map_cons,List.map_singleton,List.sum_cons,List.sum_singleton,
    show atom 0=1 by decide]
  rfl

theorem Question.keys (h : Question a s t) :
    valueKey s=SevenFirst.signed (letters a) 0 ∧ valueKey t=SevenFirst.signed (letters a) 1 := by
  have b := h.axis.2
  rw [h.pos.atom_key,h.minus.atom_key,letter_eq
    (lab_eq.mpr (show (a+16384)%16384=a%16384 by omega)),Nat.div_eq_of_lt b,
    show (a+16384)/16384=1 by omega]
  exact ⟨rfl,rfl⟩

def availableRate (a : ℕ) (x y : ℂ) :=
  if available (letters a) then m3 x y/3 else 0
def adaptiveRate (a : ℕ) (x y : ℂ) :=
  (target (letters a):ℝ)*m3 x y/96

def Feedback (s t : Code Reg) (cost : Score) :=
  ∃ u v : Score,Run 2 Herald s.proj u ∧ Run 2 Herald t.proj v ∧ cost=u+v

def OpenFeedback (s t : Code Reg) (cost : Score) :=
  ∃ u v : ℕ → Score,Stream 2 Herald s.proj u ∧ Stream 2 Herald t.proj v ∧
    cost=eventual u+eventual v

theorem Question.adaptive (h : Question a s t) (k : Feedback s t cost) : Adaptive 2 Herald cost := by
  obtain ⟨u,v,p,q,rfl⟩ := k
  have e : u+v=fun f => ∑ i,two u v i f := by funext f;rw [Fintype.sum_bool];rfl
  rw [e]
  apply Run.step _ (v:=two u v) h.read.2
  intro i
  rw [LinearMap.comp_id]
  cases i
  · exact q
  exact p

theorem Question.adaptive_parts (h : Question a s t) (n : Normal x y) :
    price s x y+price t x y=adaptiveRate a x y := by
  obtain ⟨_,e,_⟩ := SevenFirstAudit.every _ h.axis.type
  simp only [SevenFirst.checkAll,Bool.and_eq_true,decide_eq_true_eq] at e
  rw [price,price,h.keys.1,h.keys.2,gain,gain,← payout_add,e.1.2,scalar_payout n]
  rfl

theorem Question.feedback_bound (h : Question a s t) (p : Feedback s t cost) (n : Normal x y) :
    cost (input x y)≤adaptiveRate a x y := by
  obtain ⟨_,_,e,k,rfl⟩ := p
  exact (add_le_add (post_bound e x y) (post_bound k x y)).trans_eq (h.adaptive_parts n)

theorem Question.open_bound (h : Question a s t) (p : OpenFeedback s t cost) (n : Normal x y) :
    cost (input x y)≤adaptiveRate a x y := by
  obtain ⟨_,_,e,k,rfl⟩ := p
  exact (add_le_add (e.bound (fun _ r => post_bound r x y))
    (k.bound (fun _ r => post_bound r x y))).trans_eq (h.adaptive_parts n)

theorem Question.feedback_witness (h : Question a s t) :
    ∃ b,Feedback s t b ∧ ∀ x y,Normal x y → b (input x y)=adaptiveRate a x y := by
  obtain ⟨c,e,f⟩ := SevenFirstAudit.every _ h.axis.type
  simp only [SevenFirst.checkAll,Bool.and_eq_true] at e
  obtain ⟨π,w,r⟩ := h.axis.represent
  obtain ⟨u,k,d,_⟩ := run_plan f.1 e.1.1.1 (h.pos.pair_frame w)
  obtain ⟨v,g,m,_⟩ := run_plan f.2.1 e.1.1.2 (h.minus.pair_frame r)
  refine ⟨u+v,⟨u,v,k,g,rfl⟩,fun x y n => ?_⟩
  rw [Pi.add_apply,d,m,← h.adaptive_parts n,price,price,h.keys.1,h.keys.2]

end

end Heptad
#print axioms Heptad.Question.adaptive
#print axioms Heptad.Question.open_bound
#print axioms Heptad.Question.feedback_witness
