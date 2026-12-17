import HepFrame
import AbelPotential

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

def gain (i : ℕ) (x y : ℂ) := payout (bound i) x y
def price (s : Code Reg) (x y : ℂ) := gain (valueKey s) x y

theorem payout_add (a b : M) (x y : ℂ) :
    payout (a.plus b) x y=payout a x y+payout b x y := by
  rw [payout,payout,payout,SevenGame.plus_q,mul_add,add_div]

theorem payout_mono {a b : M} (e : a.below b=true) (x y : ℂ) :
    payout a x y≤payout b x y := by
  have n : 0≤factor x y := Complex.normSq_nonneg _
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (SevenGame.dominates e x y) n)
    (by norm_num)

theorem gain_nn (i : ℕ) (x y : ℂ) : 0≤gain i x y := by
  have n : 0≤factor x y := Complex.normSq_nonneg _
  refine div_nonneg (mul_nonneg n (SevenGame.q_nonnegative _ ?_ x y)) (by norm_num)
  simp only [bound,potential];split
  · assumption
  decide

theorem Ready.price (h : Ready s) (x y : ℂ) :
    mass (s.proj (input x y))=Heptad.price s x y := by
  obtain ⟨l,k,π,p⟩ := h.charted
  obtain ⟨t,q⟩ := k.index.present.real
  have r := q.moved p
  have a := k.check
  simp only [SevenFlags.checkRow,Bool.and_eq_true,decide_eq_true_eq] at a
  rw [r.mass,(r.symm.ready h).pay q,Heptad.price,r.key,(k.index.full q).part_key k.index,
    a.1.1.2]
  rfl

def Viable (s : Code Reg) := ∃ o : Code Reg,Ready o ∧ Inside s o

theorem Viable.up (h : Viable t) (k : Inside s t) : Viable s :=
  let ⟨o,q,b⟩ := h;⟨o,q,k.trans b⟩

theorem Fork.estimate (h : Fork s t z) (k : Viable t) (x y : ℂ) :
    price t x y+price z x y≤price s x y := by
  obtain ⟨o,q,b⟩ := k
  obtain ⟨l,c,π,p⟩ := q.charted
  have g := c.index.shift π
  obtain ⟨v,hv,u,hu,e,f,m⟩ := h.hit g p b
  have a := c.check
  simp only [SevenFlags.checkRow,Bool.and_eq_true,SevenFlags.adaptiveCheck,List.all_eq_true] at a
  simp only [price,e.part_key g,f.part_key g,m.part_key g,c.index.tokens,gain,bound,← payout_add]
  exact payout_mono (a.2 _ hv _ hu) x y

def Budget (x y : ℂ) (s : Code Reg) (a : ℝ) :=
  0≤a ∧ (Viable s → price s x y≤a)

theorem priced (s : Code Reg) (x y : ℂ) : Budget x y s (price s x y) :=
  ⟨gain_nn _ _ _,fun _ => le_rfl⟩

theorem barrier (x y : ℂ) : Barrier Useful (input x y) (Budget x y) := by
  refine ⟨unlocked,fun _ _ k => k.1,?_,?_⟩
  · intro s w h A l e m k
    have r := Ready.of_record l m k e
    rw [r.price];exact h.2 ⟨s,r,.refl _⟩
  intro s w h K e _ d
  obtain ⟨t,z,p,r⟩ := split_in d e
  by_cases m : Viable t
  · exact p.divide r (priced _ _ _) (priced _ _ _) ((p.estimate m _ _).trans (h.2 (m.up p.fst)))
  by_cases j : Viable z
  · exact p.swap.divide (by rw [p.group];exact r) (priced _ _ _) (priced _ _ _)
      ((p.swap.estimate j _ _).trans (h.2 (j.up p.snd)))
  exact p.divide r ⟨le_rfl,fun k => (m k).elim⟩ ⟨le_rfl,fun k => (j k).elim⟩
    (by simpa using h.1)

end

end Heptad
#print axioms Heptad.Ready.price
#print axioms Heptad.Fork.estimate
#print axioms Heptad.barrier
