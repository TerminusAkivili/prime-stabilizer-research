import HepChart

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

open SevenOdd (negWord)
open SevenSieve (support seed cores)

def Charted (s : Code Reg) := ∃ l,Listed l ∧ ∃ π,Fits s (l.map (place π))

theorem Moved.charted (h : Moved π s t) (c : Charted s) : Charted t := by
  obtain ⟨l,k,τ,p⟩ := c
  exact ⟨l,k,τ.trans π,by simpa only [List.map_map,Function.comp_def,← place_comp] using h.fits p⟩

theorem Fits.charted (h : Fits s l) (c : SevenCover.represented l) : Charted s := by
  obtain ⟨m,k,i,r,w,p⟩ := c
  obtain ⟨π,e⟩ := realize_perm r
  rw [e] at p
  have f := Listed.index k
  refine ⟨m,k,π,fits_of ((f.present.move π).distinct.of_map _) ?_
    (by rw [List.length_map,f.size,← h.length,w])⟩
  intro a ha
  obtain ⟨_,z,rfl⟩ := List.mem_map.mp ha
  exact h.signed (p _ z)

def Contains (s : Code Reg) (l : Labels) := ∀ a∈l,Signed s a

theorem pin_nil (π : Perm) : pin π 0=0 := by
  apply bin_inj (n:=7) (pin_lt _ _) (by decide)
  rw [bin_pin,bin_zero,map_zero]

theorem place_axis (π : Perm) (ha : a<128) :
    place π (negWord 1 a)=negWord 1 (pin π a) ∧
    place π (negWord 128 a)=negWord 128 (pin π a) ∧
    place π (negWord 129 a)=negWord 129 (pin π a) := by
  obtain ⟨x,x',y,y',z,z'⟩ := SevenCoreReduction.components ha
  simp only [place,sh,x,x',y,y',z,z',pin_nil]
  unfold negWord;omega

theorem selected_seed (p : Fits s l) (q : SevenCoreReduction.selected l a b c)
    (r : m.Perm (SevenSites.sites a b c)) : ∃ π,∃ t,Moved π s t ∧ Contains t (seed m) := by
  obtain ⟨ha,hb,hc,i,j,k⟩ := q
  obtain ⟨π,u,v,w⟩ := selected_perm r ha hb hc
  obtain ⟨t,h⟩ := moved π s
  have x := (h _).mp (p.signed i)
  have z := (h _).mp (p.signed j)
  have y := (h _).mp (p.signed k)
  rw [(place_axis π ha).1,u,negWord,one_mul] at x
  rw [(place_axis π hb).2.1,v,negWord] at z
  rw [(place_axis π hc).2.2,w,negWord] at y
  refine ⟨π,t,h,?_⟩
  unfold Contains seed
  dsimp only
  split_ifs <;> simp [x,z,y]

theorem Ready.core (h : Ready s) :
    ∃ π,∃ t,Moved π s t ∧ Ready t ∧ ∃ l,Contains t l ∧ (l∈cores 2 ∨ l∈cores 3) := by
  obtain ⟨a,b,c,q,m,r,_,e⟩ := h.seed (display s)
  obtain ⟨π,t,u,w⟩ := selected_seed (display s) q r
  exact ⟨π,t,u,u.ready h,_,w,e⟩

end

end Heptad
#print axioms Heptad.Fits.charted
#print axioms Heptad.Ready.core
