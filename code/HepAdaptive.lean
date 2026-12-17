import HepValue
import AbelStream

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

def Normal (x y : ℂ) := Complex.normSq x+Complex.normSq y=1

theorem scalar_payout (h : Normal x y) (c : ℤ) :
    payout (.scalar c) x y=(c:ℝ)*m3 x y/96 := by
  rw [payout,SevenGame.scalar_q _ _ h,SevenGame.invariant _ _ h];ring

theorem scalar_zero (x y : ℂ) : payout (.scalar 0) x y=0 := by
  simp [payout,M.q,M.scalar]

theorem m3_nn (h : Normal x y) : 0≤m3 x y := by
  rw [SevenGame.invariant _ _ h];exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)

theorem m3_pos (h : Normal x y) (k : ¬Ray (single x y)) : 0<m3 x y := by
  have r : single x y≠0 := by
    intro z
    have e := (mass_zero _).mpr z
    rw [pair_mass,single_zero,single_one,h] at e;norm_num at e
  have f := (magic r).mpr k
  rw [single_zero,single_one] at f
  rw [SevenGame.invariant _ _ h]
  exact mul_pos (by norm_num) (Complex.normSq_pos.mpr f)

theorem bare : ∃ s : Code Reg,s.group=⊥ ∧ Fits s [0] := by
  obtain ⟨l⟩ := has_lift (bot_le : (⊥:Directions)≤perp ⊥)
  let s : Code Reg := ⟨⊥,l⟩
  refine ⟨s,rfl,⟨by simp,fun a => ?_⟩⟩
  rw [List.mem_singleton]
  exact ⟨fun h => h.symm ▸ Signed.zero s,fun h =>
    h.unique (Signed.zero s) (h.mem.trans (tag_zero 7).symm)⟩

theorem identical_input (x y : ℂ) : input x y∈identical := ⟨_,rfl⟩

theorem post_bound (r : Run 2 Herald s.proj cost) (x y : ℂ) :
    cost (input x y)≤price s x y := by
  obtain ⟨_,h,e⟩ := r.trim erases
  have d : Factor s.proj s.proj 1 := by
    intro f g;rw [s.adjoint,s.fix];simp
  rw [e _ (identical_input x y)]
  simpa using (barrier x y).run h s.leg (priced s x y) s.fix s.leg_check one_pos d

theorem adaptive_bound (r : Adaptive 2 Herald cost) (h : Normal x y) :
    cost (input x y)≤m3 x y/2 := by
  obtain ⟨s,e,g⟩ := bare
  have t : Run 2 Herald s.proj cost := by rw [Code.empty e];exact r
  have w := post_bound t x y
  rw [price,g.key,show ([0].map atom).sum=1 by decide,gain,bound,SevenFlagAudit.root,
    scalar_payout h] at w
  norm_num at w;linarith

theorem adaptive_limit (r : Stream 2 Herald (LinearMap.id : Op Reg Reg) q)
    (h : Normal x y) : eventual q (input x y)≤m3 x y/2 :=
  r.bound fun _ t => adaptive_bound t h

end

end Heptad
#print axioms Heptad.m3_pos
#print axioms Heptad.post_bound
#print axioms Heptad.adaptive_bound
#print axioms Heptad.adaptive_limit
