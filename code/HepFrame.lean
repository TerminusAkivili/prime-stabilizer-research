import HepLocate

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

theorem Edge.tight (d : Edge H K) {J : Directions} (h : H≤J) (k : J<K) : J=H := by
  have f : ∃ v∈K,v∉J := by by_contra! p;exact k.not_ge (fun x => p x)
  obtain ⟨v,r,n⟩ := f
  refine le_antisymm ?_ h
  intro a ha
  by_contra z
  have p := J.add_mem ha (h (d.pair _ (k.le ha) z _ r (fun t => n (h t))))
  rw [← add_assoc,cancel2,zero_add] at p
  exact n p

theorem Fork.hit (h : Fork s t z) (g : Index G) (e : Fits o G) (m : Inside t o) :
    ∃ v∈levels,∃ u∈parents v,Fits s (part G u 0) ∧ Fits t (part G v 0) ∧
      Fits z (part G v (v ^^^ u)) := by
  obtain ⟨v,b,p⟩ := (g.full e).locate g (.inl full_level) m
  have c := p.proper g h.edge.lt b
  obtain ⟨u,f,r,q,w,j,_⟩ := p.descend g c h.fst h.edge.lt
  have t := same_code w (h.edge.tight w.le j.lt)
  subst r
  exact ⟨v,c,u,f,q,p,h.sibling q p g⟩

theorem place_neg (π : Perm) (k : a<32768) :
    place π (neg a)=neg (place π a) := by
  have b := place_lt π k
  refine code_inj (place_lt π (neg_spec k).1) (neg_spec b).1 ?_ ?_
  · rw [(neg_spec b).2.1,place_lab,place_lab,(neg_spec k).2.1]
  rw [(neg_spec b).2.2,phaseI,phaseI,place_phase,place_phase]
  exact (neg_spec k).2.2

theorem place_atom (π : Perm) (a : ℕ) : atom (place π a)=atom a := by
  obtain ⟨e,t,b⟩ := place_fields π a
  unfold sh at e
  simp only [atom,e,t,b,pin_wt,pin_and]

theorem Index.tokens (g : Index G) (π : Perm) :
    SevenFlags.tokens (G.map (place π))=SevenFlags.tokens G := by
  rw [SevenFlags.tokens,SevenFlags.tokens,List.map_map]
  refine List.map_congr_left fun a h => ?_
  simp only [Function.comp_apply,← place_neg π (g.bound a h),place_atom]

theorem Index.move_at (g : Index G) (π : Perm) (h : i<16) :
    (G.map (place π))[i]! = place π G[i]! := by
  rw [getElem!_pos (G.map (place π)) i (by rwa [List.length_map,g.size]),
    getElem!_pos G i (h.trans_eq g.size.symm),List.getElem_map]

theorem Index.shift (g : Index G) (π : Perm) : Index (G.map (place π)) := by
  have b := g.present.move π
  refine ⟨by rw [List.length_map,g.size],by rw [g.move_at π (by decide),g.id,place_zero],
    b.bound,b.distinct,fun i hi j hj => ?_⟩
  rw [g.move_at π hi,g.move_at π hj,g.move_at π (xor16 hi hj)]
  exact place_joins _ (g.plus _ hi _ hj)

theorem Moved.key (h : Moved π s t) : valueKey t=valueKey s := by
  rw [(h.fits (display s)).key,(display s).key,List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun _ _ => place_atom _ _))

theorem Moved.mass (h : Moved π s t) (x y : ℂ) :
    RankTransfer.mass (t.proj (input x y))=RankTransfer.mass (s.proj (input x y)) := by
  have e := h.proj (input x y)
  rw [gate_input] at e
  apply Complex.ofReal_injective
  rw [← bracket_self,← bracket_self,e,(gate π).gram]

end

end Heptad
#print axioms Heptad.Fork.hit
#print axioms Heptad.Index.shift
#print axioms Heptad.Index.tokens
#print axioms Heptad.Moved.mass
