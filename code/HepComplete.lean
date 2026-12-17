import HepFour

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
open SevenSieve (comm span extend mul xspan signs cores sixCore)
open SevenSection (unsigned)
open SevenFlags (clock)
open SevenColumns (cases7 matrices row transform)
variable {e t' : ℕ}
open SevenSieve (support label)
open SevenPairAll (first second)

theorem Ready.sorted (h : Ready s) (k : Base s)
    (p : Pair s (first a b c d e t') (second a b c d e t'))
    (w : t'∈cases7) (h₁ : a≤b) (h₂ : b≤c) (h₃ : c≤d) (h₄ : d≤e)
    (h₅ : e<16) : Charted s := by
  let x := first a b c d e t'
  let y := second a b c d e t'
  have g := parity_fifth k p.1.1 p.2.1.1 (by omega) (by omega) (by omega) (by omega) h₅
  have ok := p.1.1.commutes p.2.1.1
  have hp : (x,y)∈SevenSieve.pairs a b c d := by
    unfold SevenSieve.pairs
    rw [g,if_neg (not_lt_of_ge h₄)]
    refine List.mem_filterMap.mpr ⟨t',w,?_⟩
    change (if x != 0 && y != 0 && x != y && SevenSieve.comm x y then
      some (x,y) else none) = some (x,y)
    rw [if_pos]
    simp only [Bool.and_eq_true,bne_iff_ne]
    exact ⟨⟨⟨p.2.2.1,p.2.2.2.1⟩,p.2.2.2.2⟩,ok⟩
  have cd : [c,d]∈SevenSieve.sorted 2 b 16 := by
    apply SevenPairAll.sorted_cons h₂ (by omega)
    apply SevenPairAll.sorted_cons h₃ (by omega)
    simp [SevenSieve.sorted]
  obtain ⟨u,hu,v,hv,f⟩ := p.four k h.size
  refine f.charted (SevenComplete.rank_two _ (SevenPairAll.trial_index h₁ (by omega)) _
    ?_ (h.necessary f))
  exact List.mem_flatMap.mpr ⟨(x,y),List.mem_flatMap.mpr ⟨[c,d],cd,hp⟩,
    List.mem_flatMap.mpr ⟨u,hu,List.mem_map_of_mem hv⟩⟩

theorem Ready.six (h : Ready s) (k : Base s) : Charted s := by
  obtain ⟨i,j,p⟩ := k.pair h.size
  obtain ⟨u,v,q,w⟩ := p.reduced
  obtain ⟨a,b,c,d,e,r,h₁,h₂,h₃,h₄,h₅⟩ := sort5 u v
  obtain ⟨π,z,x,y⟩ := present_pair q r (by omega) (by omega) (by omega) (by omega) h₅
  obtain ⟨t,f⟩ := moved π s
  exact f.symm.charted ((f.ready h).sorted (f.base k z) (f.packed q x y) w h₁ h₂ h₃ h₄ h₅)

/-- Exhaustion starts from an arbitrary useful successful Kraus operator.
The witness includes a genuine permutation and all sixteen signed words. -/
theorem Ready.charted (h : Ready s) : Charted s := by
  obtain ⟨π,t,m,w,l,k,e⟩ := h.core
  apply m.symm.charted
  rcases e with e|e
  · rw [SevenCores.dependent,List.mem_cons,List.mem_singleton] at e
    rcases e with rfl|rfl
    · exact (w.no_two k).elim
    obtain ⟨τ,z,g,r⟩ := rotate_six k
    exact g.symm.charted ((g.ready w).six r)
  exact w.triple k e

end

end Heptad
#print axioms Heptad.Ready.sorted
#print axioms Heptad.Ready.six
#print axioms Heptad.Ready.charted
