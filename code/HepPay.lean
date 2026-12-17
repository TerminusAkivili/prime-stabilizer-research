import HepLink
import HepTensor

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

open SevenGame (factor M)
open SevenCoreReduction (coveredSeed)

theorem Ready.seed (h : Ready s) (p : Fits s l) :
    ∃ a b c,SevenCoreReduction.selected l a b c ∧
      ∃ w,w.Perm (SevenSites.sites a b c) ∧ coveredSeed w := by
  obtain ⟨A,d,e,n⟩ := h.correct
  exact SevenLink.core (p.decoded d e n) p.group (p.six d)

theorem add_left {M : Type} [Fintype M] (f g h : M → ℂ) :
    bracket (f+g) h=bracket f h+bracket g h := by simp [bracket,add_mul,sum_add_distrib]

theorem add_right {M : Type} [Fintype M] (f g h : M → ℂ) :
    bracket f (g+h)=bracket f g+bracket f h := by simp [bracket,mul_add,sum_add_distrib]

set_option maxHeartbeats 500000 in
theorem eval_matrix {m : M} (a b : Out → ℂ)
    (r : SevenMatrix.packed m=SevenMatrix.view (16*bracket a a)
      (16*bracket b b) (16*bracket a b)) (x y : ℂ) :
    m.q x y=16*mass (x • a+y • b) := by
  simp only [SevenMatrix.packed,SevenMatrix.view,Prod.mk.injEq,bracket_self] at r
  rw [M.q,r.1,r.2.1,r.2.2.1,r.2.2.2,mass_re (x • a+y • b),add_left,add_right,add_right]
  simp only [bracket_scale,bracket_scale_left,bracket_self a,bracket_self b,← bracket_symm a b,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat]
  ring

theorem Fits.compressed (p : Fits s l) (d : ExactDecoder s A) (x y : ℂ) :
    (SevenFlags.gram l).q x y=16*mass (x • A (D 1)+y • A (D 2)) := by
  apply eval_matrix
  have k : Fintype.card s.group=16 := terminal_iff.mpr d.size
  simpa only [p.entries,k,Nat.cast_ofNat,d.iso] using SevenMatrix.compression l

def payout (m : M) (x y : ℂ) := factor x y*m.q x y/16

theorem Ready.pay (h : Ready s) (p : Fits s l) (x y : ℂ) :
    mass (s.proj (input x y))=payout (SevenFlags.gram l) x y := by
  obtain ⟨A,d,e,_⟩ := h.correct
  rw [← d.mass,live_columns d.live.safe e,mass_scale,payout,p.compressed d,← Complex.normSq_eq_norm_sq]
  unfold factor SevenLinear.F
  ring

end

end Heptad
#print axioms Heptad.Ready.seed
#print axioms Heptad.Ready.pay
