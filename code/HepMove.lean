import HepShuffle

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

theorem pin_inv (π : Perm) (h : a<128) : pin π.symm (pin π a)=a := by
  apply bin_inj (n:=7) (pin_lt _ _) h
  rw [bin_pin,bin_pin]
  exact (shuffle π).symm_apply_apply _

theorem place_inv (π : Perm) (a : ℕ) : place π.symm (place π a)=a := by
  rw [place,(place_fields π a).1,(place_fields π a).2.1,(place_fields π a).2.2,
    pin_inv π (a:=sh a) (Nat.mod_lt _ (by decide : 0<128)),
    pin_inv π (a:=SevenFlags.clock a) (Nat.mod_lt _ (by decide : 0<128))]
  unfold sh SevenFlags.shift SevenFlags.clock;omega

theorem place_comp (π τ : Perm) (a : ℕ) :
    place (π.trans τ) a=place τ (place π a) := by
  have g (a : ℕ) : pin (π.trans τ) a=pin τ (pin π a) := by
    unfold pin
    rw [bin_num];rfl
  rw [place,place,(place_fields π a).1,(place_fields π a).2.1,(place_fields π a).2.2,g,g]

theorem place_zero (π : Perm) : place π 0=0 := by
  have e : pin π 0=0 := by
    apply bin_inj (n:=7) (pin_lt _ _) (by decide)
    rw [bin_pin,bin_zero,map_zero]
  rw [place,show sh 0=0 from rfl,show SevenFlags.clock 0=0 from rfl,e]

theorem place_joins (π : Perm) (h : Joins a b c) : Joins (place π a) (place π b) (place π c) := by
  have x : (lab (place π b)).2 (lab (place π a)).1=(lab b).2 (lab a).1 := by
    rw [coupling,coupling,(place_fields π a).1,(place_fields π b).2.1,pin_and]
  exact ⟨by rw [place_lab,place_lab,place_lab,h.1,map_add],
    by simp only [x,phaseI,place_phase];exact h.2⟩

theorem Present.move (p : Present l) (π : Perm) : Present (l.map (place π)) := by
  refine ⟨by simpa only [place_zero] using List.mem_map_of_mem (f:=place π) p.zero,?_,?_,?_⟩
  · intro i h
    obtain ⟨a,e,rfl⟩ := List.mem_map.mp h;exact place_lt π (p.bound a e)
  · rw [List.map_map,show lab ∘ place π=(gate π).lab ∘ lab from funext (place_lab π),
      ← List.map_map]
    exact p.distinct.map (gate π).lab.injective
  intro a ha b hb
  obtain ⟨i,k,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,m,rfl⟩ := List.mem_map.mp hb
  obtain ⟨u,w,h⟩ := p.add i k j m
  exact ⟨_,List.mem_map_of_mem w,place_joins _ h⟩

def Moved (π : Perm) (s t : Code Reg) := ∀ a,Signed s a ↔ Signed t (place π a)

theorem Fits.moved (p : Fits s l) (q : Fits t (l.map (place π))) : Moved π s t := by
  intro a
  rw [← p.mem,← q.mem,List.mem_map]
  exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,e⟩ =>
    ((place_inv π _).symm.trans ((congrArg (place π.symm) e).trans (place_inv π a))) ▸ h⟩

theorem moved (π : Perm) (s : Code Reg) : ∃ t,Moved π s t := by
  obtain ⟨t,h⟩ := ((display s).present.move π).real
  exact ⟨t,(display s).moved h⟩

theorem Moved.symm (h : Moved π s t) : Moved π.symm t s := by
  intro a;rw [h (place π.symm a),show place π (place π.symm a)=a from place_inv π.symm a]

theorem Moved.fits (h : Moved π s t) (p : Fits s l) : Fits t (l.map (place π)) := by
  refine ⟨((p.present.move π).distinct.of_map _),fun a => ?_⟩
  rw [List.mem_map, h.symm a]
  constructor
  · rintro ⟨i,e,rfl⟩;rw [place_inv];exact p.signed e
  intro u
  exact ⟨_,(p.mem _).mpr u,place_inv π.symm a⟩

theorem Moved.size (h : Moved π s t) : Fintype.card t.group=Fintype.card s.group := by
  rw [← (h.fits (display s)).length,List.length_map,(display s).length]

end

end Heptad
#print axioms Heptad.moved
#print axioms Heptad.Moved.size
#print axioms Heptad.place_joins
