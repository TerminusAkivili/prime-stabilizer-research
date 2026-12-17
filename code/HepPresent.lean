import HepContain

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

def Joins (a b c : ℕ) :=
  lab c=lab a+lab b ∧ phaseI a*phaseI b=(lab b).2 (lab a).1*phaseI c

structure Present (l : Labels) : Prop where
  zero : 0 ∈ l
  bound : ∀ a ∈ l,a<32768
  distinct : (l.map lab).Nodup
  add : ∀ a∈l,∀ b∈l,∃ c∈l,Joins a b c

theorem Fits.present (h : Fits s l) : Present l := by
  refine ⟨h.group.identity,h.bound,List.Nodup.map_on
    (fun _ e _ t p => (h.signed e).unique (h.signed t) p) h.nd,?_⟩
  intro a ha b hb
  have q := h.group.abelian a ha b hb
  exact ⟨SevenSieve.mul a b,h.group.closed a ha b hb,lab_mul q,signed_mul q⟩

theorem Present.inj (p : Present l) : ∀ a∈l,∀ b∈l,lab a=lab b → a=b :=
  (List.nodup_map_iff_inj_on (p.distinct.of_map _)).mp p.distinct

theorem Present.real (p : Present l) : ∃ s,Fits s l := by
  let H : AddSubgroup (Label Reg) :=
    { carrier := {u | ∃ a∈l,lab a=u}
      zero_mem' := ⟨0,p.zero,tag_zero 7⟩
      add_mem' := by
        rintro _ _ ⟨a,h,rfl⟩ ⟨b,k,rfl⟩
        obtain ⟨c,t,q,_⟩ := p.add _ h _ k
        exact ⟨_,t,q⟩
      neg_mem' := by
        intro u h
        rw [neg_eq_of_add_eq_zero_left (show u+u=0 by
          rw [← two_nsmul];exact (binary 7).labels _)]
        exact h }
  have t (u : H) : ∃ a∈l,lab a=u.val := u.property
  choose b k r using t
  have id (u : H) (a : ℕ) (h : a∈l) (e : lab a=u.val) : b u=a :=
    p.inj _ (k _) _ h ((r _).trans e.symm)
  let L : Lift H := {
    c := fun u => phaseI (b u)
    unit := fun _ => by simp [phaseI]
    zero := by
      rw [id 0 0 p.zero (tag_zero 7)]
      exact pow_zero _
    product := by
      intro u v
      obtain ⟨c,h,q,w⟩ := p.add _ (k u) _ (k v)
      rw [id (u+v) c h (q.trans (congrArg₂ (· + ·) (r u) (r v))),w,r u,r v] }
  let s : Code Reg := ⟨H,L⟩
  have atIndex (a) (h : a∈l) : Signed s a :=
    ⟨p.bound _ h,show lab a∈H from ⟨a,h,rfl⟩,congrArg phaseI (id _ _ h rfl)⟩
  refine ⟨s,p.distinct.of_map _,fun a => ⟨atIndex a,fun h => ?_⟩⟩
  obtain ⟨c,hc,e⟩ := (show ∃ c∈l,lab c=lab a from h.mem)
  exact (h.unique (atIndex _ hc) e.symm).symm ▸ hc

theorem Fits.onto (h : Fits s l) (u : Label Reg) :
    u∈s.group ↔ ∃ a∈l,lab a=u := by
  constructor
  · intro z
    obtain ⟨a,e,r⟩ := word_of _ _ z
    exact ⟨a,(h.mem _).mpr e,r⟩
  rintro ⟨_,k,rfl⟩;exact (h.signed k).mem

theorem Fits.sub (h : Fits s l) (k : Fits t m) : Inside s t ↔ l⊆m :=
  ⟨fun q i hi => (k.mem i).mpr (q _ (h.signed hi)),fun q i hi => k.signed (q ((h.mem i).mpr hi))⟩

end

end Heptad
#print axioms Heptad.Present.real
#print axioms Heptad.Fits.onto
