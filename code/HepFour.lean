import HepParity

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

theorem clear_face (k : u∈face) (h : digit u 0=0) : u=0 := by
  have e : ∀ i∈face,digit i 0=0 → i=0 := by decide
  exact e _ k h

theorem next_fresh (q : u ∉ xspan l) (e : (xspan l).Nodup) :
    (xspan (l++[u])).Nodup := by
  have k : xspan (l++[u])=xspan l++(xspan l).map (· ^^^ u) := by simp [xspan]
  rw [k];apply fresh_extend e
  exact fun _ a _ b h => q (h ▸ SevenSection.closed a b)

theorem Pair.four (p : Pair s a b) (h : Base s) (t : Terminal s) :
    ∃ u∈signs a,∃ v∈signs b,Fits s (extend (extend (span sixCore) u) v) := by
  obtain ⟨x,y,e,f,g⟩ := p
  obtain ⟨u,hu,j,r⟩ := get_sign x.1.1 x.1.2
  obtain ⟨v,hv,k,z⟩ := get_sign y.1.1 y.1.2
  have c := (h.span.extend j).extend k
  have id : xspan (unsigned sixCore)=face := by rw [← h.expand,six_face]
  have q : a∉xspan (unsigned sixCore) := by
    rw [id];exact fun ha => e (clear_face ha x.2)
  have w : b∉xspan (unsigned sixCore ++ [a]) := by
    rw [SevenSection.snoc,id]
    rintro (i|⟨i,hi,t⟩)
    · exact f (clear_face i y.2)
    have m := congrArg (digit · 0) t
    change digit (i ^^^ a) 0=digit b 0 at m
    rw [digit_sum,x.2,y.2,Nat.xor_zero] at m
    rw [clear_face hi m,Nat.zero_xor] at t
    exact g t
  refine ⟨u,hu,v,hv,Fits.finish c ?_ ?_ t⟩
  · have n := next_fresh w (next_fresh q (by rw [id];decide))
    rw [(h.span.extend j).mods k,h.span.mods j,h.expand,r,z]
    simpa only [xspan,List.foldl_append,List.foldl_cons,List.foldl_nil] using n
  rw [(h.span.extend j).mods k,h.span.mods j,six_face]
  simp [face]

theorem Moved.base (m : Moved π s t) (h : Base s) (e : pin π 63=63) : Base t := by
  have x := (m (SevenOdd.negWord 1 63)).mp (h _ (by decide))
  have z := (m (SevenOdd.negWord 128 63)).mp (h _ (by decide))
  rw [(place_axis π (by decide : 63<128)).1,e] at x
  rw [(place_axis π (by decide : 63<128)).2.1,e] at z
  intro a ha
  rcases List.mem_cons.mp ha with rfl|g
  · exact x
  rw [List.mem_singleton] at g;subst a;exact z

theorem Moved.mem (m : Moved π s t) (h : Member s a) : Member t (place π a) := by
  obtain ⟨w,hw,p,q⟩ := get_sign h.1 h.2
  have e : lab (place π w)=lab (place π a) := by
    rw [place_lab,place_lab,lab_eq.mpr (q.trans (Nat.mod_eq_of_lt h.1).symm)]
  exact ⟨(place_low π h.1).2, e ▸ ((m _).mp p).mem⟩

theorem Moved.packed (m : Moved π s t) (p : Pair s u v)
    (r : place π u=first a b c d e t') (w : place π v=second a b c d e t') :
    Pair t (first a b c d e t') (second a b c d e t') := by
  have x := m.mem p.1.1
  have z := m.mem p.2.1.1
  rw [r] at x;rw [w] at z
  refine ⟨packed_start x,packed_start z,?_,?_,?_⟩
  · intro q
    exact p.2.2.1 ((place_inv π u).symm.trans (by rw [r,q,place_zero]))
  · intro q
    exact p.2.2.2.1 ((place_inv π v).symm.trans (by rw [w,q,place_zero]))
  intro q
  exact p.2.2.2.2 ((place_inv π u).symm.trans (by rw [r,q,← w,place_inv]))

end

end Heptad
#print axioms Heptad.Pair.four
#print axioms Heptad.Moved.packed
