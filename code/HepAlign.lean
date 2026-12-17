import HepStatic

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

def AtFrame (π : Perm) (s : Code Reg) (l : Labels) :=
  ∀ a,a∈l ↔ Signed s (place π a)

theorem place_id (a : ℕ) : place (Equiv.refl _) a=a := by
  have e : (Equiv.refl (Fin 7)).trans (Equiv.refl _)=Equiv.refl _ := rfl
  rw [← e,place_comp]
  exact place_inv (Equiv.refl _) a

theorem Fits.frame (p : Fits s l) : AtFrame (Equiv.refl _) s l :=
  fun a => by rw [place_id,p.mem]

theorem Moved.frame (h : Moved π s t) (p : Fits s l) : AtFrame π t l :=
  fun a => (p.mem a).trans (h a)

theorem AtFrame.relay (h : AtFrame π s l) (e : aligns i m l=true) :
    ∃ τ,AtFrame τ s m := by
  simp only [aligns,SevenPaths.sameSet,Bool.and_eq_true,List.all_eq_true,
    List.contains_iff_mem] at e
  obtain ⟨τ,f⟩ := realize_perm e.1
  rw [f] at e
  refine ⟨τ.trans π,fun a => ?_⟩
  rw [place_comp,← h]
  constructor
  · exact fun k => e.2.1 _ (List.mem_map_of_mem k)
  intro k
  obtain ⟨x,w,b⟩ := List.mem_map.mp (e.2.2 _ k)
  have t : x=a := (place_inv τ x).symm.trans (by rw [b,place_inv])
  exact t ▸ w

theorem AtFrame.code (h : AtFrame π s l) (n : l.Nodup) :
    ∃ t,Fits t l ∧ Moved π t s := by
  obtain ⟨t,k⟩ := moved π.symm s
  refine ⟨t,⟨n,fun a => ?_⟩,k.symm⟩
  rw [h];exact (k.symm a).symm

theorem AtFrame.terminal (p : AtFrame π s l) (h : Listed l) :
    Ready s ∧ valueKey s=key (tokens l) full 0 := by
  obtain ⟨t,u,m⟩ := p.code (h.index.nd.of_map _)
  exact ⟨m.ready (h.ready u),m.key.trans ((h.index.full u).part_key h.index)⟩

theorem Index.reindex (g : Index G) (π : Perm) (v d a : ℕ) :
    a∈part G v d ↔ place π a∈part (G.map (place π)) v d := by
  have e (i) (q : keep v i) :
      changeWord (d.testBit i) (G.map (place π))[i]! = 
        place π (changeWord (d.testBit i) G[i]!) := by
    rw [g.move_at π q.1,changeWord,changeWord]
    split
    · exact (place_neg _ (g.bound _ (g.at_mem q.1))).symm
    rfl
  rw [in_part,in_part]
  constructor
  · rintro ⟨i,k,rfl⟩;exact ⟨i,k,e _ k⟩
  rintro ⟨i,k,z⟩
  rw [e _ k] at z
  exact ⟨i,k,(place_inv π _).symm.trans (by rw [z,place_inv])⟩

theorem AtFrame.part (p : AtFrame π s (SevenPaths.part G v d)) (g : Index G) :
    Fits s (SevenPaths.part (G.map (place π)) v d) := by
  refine ⟨((g.shift π).nd_part _ _).of_map _,fun a => ?_⟩
  obtain ⟨i,rfl⟩ : ∃ i,place π i=a := ⟨_,place_inv π.symm a⟩
  exact (g.reindex π v d i).symm.trans (p i)

theorem Index.frame (g : Index G) (p : Fits s (part (G.map (place π)) v d)) :
    AtFrame π s (part G v d) := fun i => (g.reindex π v d i).trans (p.mem _)

end

end Heptad
#print axioms Heptad.AtFrame.relay
#print axioms Heptad.AtFrame.terminal
#print axioms Heptad.AtFrame.part
