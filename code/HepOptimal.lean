import HepCircuit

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

def Universal (c : Score) :=
  ∀ ψ : Inp,mass ψ=1 → ¬Ray ψ → 0<c (copies 7 ψ)

def General (c : Score) :=
  Adaptive 2 Herald c ∨ ∃ q,Stream 2 Herald (LinearMap.id : Op Reg Reg) q ∧ c=eventual q

theorem General.bound (h : General cost) (e : Normal x y) :
    cost (input x y)≤m3 x y/2 := by
  rcases h with h|⟨_,k,rfl⟩
  · exact adaptive_bound h e
  exact adaptive_limit k e

theorem witnesses :
    ∃ T : Arm → Code Reg,(∀ i,Fits (T i) (armG i) ∧ Ready (T i)) ∧
    Static 2 Herald (bothA T) ∧ OneRound (four T) ∧ Universal (bothA T) ∧ Universal (four T) ∧
    ∀ ψ : Inp,mass ψ=1 → bothA T (copies 7 ψ)=m3 (ψ 0) (ψ 1)/3 ∧
      four T (copies 7 ψ)=m3 (ψ 0) (ψ 1)/2 := by
  choose T w r using real_arm
  refine ⟨T,fun i => ⟨w i,r i⟩,bothA_fixed w r,four_round w r,?_,?_,?_⟩
  · intro ψ n p
    rw [pair_mass] at n
    rw [← input_of ψ,(all_pay w r n).1]
    exact div_pos (m3_pos n (by rwa [single_pair])) (by norm_num)
  · intro ψ n p
    rw [pair_mass] at n
    rw [← input_of ψ,(all_pay w r n).2]
    exact div_pos (m3_pos n (by rwa [single_pair])) (by norm_num)
  intro ψ n;rw [pair_mass] at n
  rw [← input_of ψ];exact all_pay w r n

/-- A simultaneous optimum, with positivity imposed on every nonstabilizer
input and with no common bound on the lengths of finite accepted records. -/
theorem seven_optimal (ψ : Inp) (h : mass ψ=1) :
    IsGreatest (rates (fun c => Static 2 Herald c ∧ Universal c) (copies 7 ψ))
      (m3 (ψ 0) (ψ 1)/3) ∧
    IsGreatest (rates (fun c => General c ∧ Universal c) (copies 7 ψ))
      (m3 (ψ 0) (ψ 1)/2) ∧
    IsGreatest (rates (fun c => OneRound c ∧ Universal c) (copies 7 ψ))
      (m3 (ψ 0) (ψ 1)/2) := by
  obtain ⟨T,_,k,r,u,v,w⟩ := witnesses
  obtain ⟨a,b⟩ := w ψ h
  rw [pair_mass] at h
  refine ⟨⟨⟨_,⟨k,u⟩,a⟩,?_⟩,⟨⟨_,⟨.inl r.adaptive,v⟩,b⟩,?_⟩,⟨⟨_,⟨r,v⟩,b⟩,?_⟩⟩
  · rintro _ ⟨_,⟨e,_⟩,rfl⟩;rw [← input_of ψ];exact fixed_bound e h
  · rintro _ ⟨_,⟨e,_⟩,rfl⟩;rw [← input_of ψ];exact e.bound h
  rintro _ ⟨_,⟨e,_⟩,rfl⟩;rw [← input_of ψ];exact adaptive_bound e.adaptive h

end

end Heptad
#print axioms Heptad.witnesses
#print axioms Heptad.seven_optimal
