import HepSpan
import SevenSectionAll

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

theorem triples_valid (h : l∈cores 3) :
    (xspan (unsigned l)).Nodup ∧ (xspan (unsigned l)).length=8 := by
  have c : SevenHints.core3.all (fun u =>
      let d := xspan (unsigned u)
      d.length == 8 && d.eraseDups.length == 8)=true := by decide +kernel
  rw [SevenCores.triple] at h
  have e := List.all_eq_true.mp c l h
  simp only [Bool.and_eq_true,beq_iff_eq] at e
  exact ⟨erase_full (e.2.trans e.1.symm),e.1⟩

theorem more (p : Terminal s) (h : l.length<16) :
    ∃ u,u<16384 ∧ lab u∈s.group ∧ u∉l := by
  by_contra! e
  have k : (univ : Finset s.group).image Subtype.val ⊆ (l.map lab).toFinset := by
    intro v hv
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    obtain ⟨u,hu,r⟩ := lab_lt z.val
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,e _ hu (r.symm ▸ z.property),r⟩)
  have i := (card_le_card k).trans (List.toFinset_card_le _)
  rw [card_image_of_injective _ Subtype.val_injective,card_univ,p,List.length_map] at i
  omega

theorem adds_in (h : lab u∈s.group) (k : lab a∈s.group) (e : a ^^^ v=u) :
    lab v∈s.group := by
  have z : v=a ^^^ u := by rw [← e,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  rw [z,lab_add];exact s.group.add_mem k h

theorem Ready.triple (h : Ready s) (k : Contains s l) (e : l∈cores 3) : Charted s := by
  obtain ⟨d,f⟩ := triples_valid e
  obtain ⟨u,hu,hm,hn⟩ := more h.size (f.trans_lt (by decide))
  have c (a) (ha : a∈l) : comm u a=true :=
    compatible.mp (s.sign.iso (k _ ha).mem _ hm)
  obtain ⟨a,ha,v,r,z⟩ := SevenSectionAll.every_extension l e u hu c hn
  have w := k.span.unsigned_mem (k.expand.symm ▸ ha)
  have g : v<16384 := by
    rw [show v=a ^^^ u by rw [← r,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]]
    exact xor14 (x_lt ha) hu
  obtain ⟨t,b,j,tv⟩ := get_sign g (adds_in hm w r)
  have plus := k.span.extend j
  have q := k.span.mods j
  rw [k.expand,tv] at q
  have nd : (unsigned (extend (span l) t)).Nodup := by
    rw [q]
    apply fresh_extend d
    intro i hi j hj ij
    exact hn (r ▸ SevenSection.closed ha (ij ▸ SevenSection.closed hi hj))
  have p := Fits.finish plus nd (by rw [q,List.length_append,List.length_map,f]) h.size
  exact p.charted (z _ b (h.necessary p))

end

end Heptad
#print axioms Heptad.triples_valid
#print axioms Heptad.Ready.triple
