import HepLevels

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

theorem Index.unique (g : Index G) (a : i<16) (b : j<16) (e : lab G[i]! = lab G[j]!) : i=j := by
  have k : i<(G.map lab).length := by rwa [List.length_map,g.size]
  have t : j<(G.map lab).length := by rwa [List.length_map,g.size]
  apply (g.nd.getElem_inj_iff (hi:=k) (hj:=t)).mp
  rw [List.getElem_map,List.getElem_map]
  rwa [getElem!_pos G _ (a.trans_eq g.size.symm),getElem!_pos G _ (b.trans_eq g.size.symm)] at e

theorem Index.plain (g : Index G) (e : Valid v) : ∃ s,Fits s (part G v 0) := by
  apply Present.real
  refine ⟨in_plain.mpr ⟨_,e.id,g.id⟩,?_,g.nd_part _ _,?_⟩
  · intro a ha
    obtain ⟨_,k,rfl⟩ := in_plain.mp ha
    exact g.bound _ (g.at_mem k.1)
  intro a ha b hb
  obtain ⟨i,h,rfl⟩ := in_plain.mp ha
  obtain ⟨j,k,rfl⟩ := in_plain.mp hb
  exact ⟨_,in_plain.mpr ⟨_,e.add h k,rfl⟩,g.plus _ h.1 _ k.1⟩

theorem Index.full (g : Index G) (p : Fits s G) : Fits s (part G full 0) := by
  refine ⟨(g.nd_part _ _).of_map _,fun a => ?_⟩
  rw [in_plain,← p.mem]
  simp only [keep_full]
  exact ⟨fun ⟨i,h,k⟩ => k ▸ g.at_mem h,g.locate⟩

theorem Fits.kept (p : Fits s (part G v 0)) (g : Index G) (k : i<16) :
    lab G[i]!∈s.group ↔ keep v i := by
  rw [p.onto]
  constructor
  · rintro ⟨a,h,e⟩
    obtain ⟨j,q,rfl⟩ := in_plain.mp h
    exact g.unique q.1 k e ▸ q
  exact fun e => ⟨_,in_plain.mpr ⟨i,e,rfl⟩,rfl⟩

theorem Fits.where_kept (p : Fits s (part G v d)) (g : Index G) (k : i<16) :
    lab G[i]!∈s.group ↔ keep v i := by
  have q (j : ℕ) (h : j<16) : lab (changeWord (d.testBit j) G[j]!)=lab G[j]! := by
    unfold changeWord;split
    · exact (neg_spec (g.bound _ (g.at_mem h))).2.1
    rfl
  rw [p.onto]
  constructor
  · rintro ⟨a,h,e⟩
    obtain ⟨j,w,rfl⟩ := in_part.mp h
    exact g.unique w.1 k ((q j w.1).symm.trans e) ▸ w
  exact fun e => ⟨_,in_part.mpr ⟨i,e,rfl⟩,q i k⟩

theorem Fits.at_part (p : Fits s (part G v d)) (e : keep v i) :
    Signed s (changeWord (d.testBit i) G[i]!) :=
  p.signed (in_part.mpr ⟨i,e,rfl⟩)

theorem Fits.at_plain (p : Fits s (part G v 0)) (e : keep v i) :
    Signed s G[i]! := p.signed (in_plain.mpr ⟨i,e,rfl⟩)

theorem Fits.slots (p : Fits s (part G v 0)) {a : Label Reg} (h : a∈s.group) :
    ∃ i,keep v i ∧ lab G[i]! = a := by
  obtain ⟨w,b,rfl⟩ := (p.onto _).mp h
  obtain ⟨i,q,rfl⟩ := in_plain.mp b
  exact ⟨_,q,rfl⟩

end

end Heptad
#print axioms Heptad.Index.plain
#print axioms Heptad.Fits.kept
#print axioms Heptad.Fits.where_kept
