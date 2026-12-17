import HepPlain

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

theorem parent_sub (e : u∈parents v) (h : keep u i) : keep v i := by
  obtain ⟨_,r,q,rfl⟩ := parent_iff.mp e
  exact ((keep_mask q).mp h).1

theorem parent_add (e : u∈parents v) (a : keep v i) (b : keep v j)
    (n : ¬keep u i) (m : ¬keep u j) (p : Valid v) : keep u (i ^^^ j) := by
  obtain ⟨_,r,q,rfl⟩ := parent_iff.mp e
  rw [keep_mask q] at n m ⊢
  refine ⟨p.add a b,?_⟩
  have z := mt (And.intro a) n
  have t := mt (And.intro b) m
  rw [SevenProduct.other];omega

theorem Fits.edge (p : Fits t (part G v 0)) (q : Fits s (part G u 0))
    (g : Index G) (k : v∈levels) (e : u∈parents v) : Inside s t ∧ Edge s.group t.group := by
  have h : Inside s t := by
    intro a ha
    obtain ⟨_,w,rfl⟩ := in_plain.mp ((q.mem _).mpr ha)
    exact p.at_plain (parent_sub e w)
  have b : Valid v := .inl k
  refine ⟨h,⟨lt_of_le_of_ne h.le (fun f => ?_),?_⟩⟩
  · apply (parent_iff.mp e).1
    apply distinguish (valid_parent k e).lt b.lt
    intro i
    by_cases d : i<16
    · rw [← q.kept g d,← p.kept g d,f]
    simp [keep,d]
  intro a ha na c hc nc
  obtain ⟨i,w,rfl⟩ := p.slots ha
  obtain ⟨j,z,rfl⟩ := p.slots hc
  rw [q.kept g w.1] at na
  rw [q.kept g z.1] at nc
  rw [← (g.plus _ w.1 _ z.1).1,q.kept g (xor16 w.1 z.1)]
  exact parent_add e w z na nc b

theorem Fork.sibling (p : Fork s t z) (q : Fits s (part G u 0)) (k : Fits t (part G v 0))
    (g : Index G) : Fits z (part G v (v ^^^ u)) := by
  have x (i) (h : keep v i) : Signed z (changeWord ((v ^^^ u).testBit i) G[i]!) := by
    rw [changeWord,Nat.testBit_xor,h.2]
    by_cases w : u.testBit i=true
    · rw [w];exact p.snd _ (q.at_plain ⟨h.1,w⟩)
    rw [Bool.eq_false_iff.mpr w]
    exact p.outside (k.at_plain h) (mt (q.kept g h.1).mp fun b => w b.2)
  refine ⟨(g.nd_part _ _).of_map _,fun a => ⟨?_,?_⟩⟩
  · intro r
    obtain ⟨_,w,rfl⟩ := in_part.mp r
    exact x _ w
  intro h
  obtain ⟨i,w,f⟩ := k.slots (show lab a∈t.group by rw [← p.group];exact h.mem)
  exact in_part.mpr ⟨i,w,(x _ w).unique h (by
    unfold changeWord;split
    · rw [(neg_spec (k.at_plain w).1).2.1];exact f
    exact f)⟩

theorem Index.fork (g : Index G) (q : Fits s (part G u 0)) (k : v∈levels) (e : u∈parents v) :
    ∃ t z,Fork s t z ∧ Fits t (part G v 0) ∧ Fits z (part G v (v ^^^ u)) := by
  obtain ⟨t,h⟩ := g.plain (v:=v) (.inl k)
  obtain ⟨m,n⟩ := h.edge q g k e
  obtain ⟨z,r⟩ := n.fork m
  exact ⟨_,_,r,h,r.sibling q h g⟩

end

end Heptad
#print axioms Heptad.Fits.edge
#print axioms Heptad.Fork.sibling
#print axioms Heptad.Index.fork
