import HepAttest
import AbelFirst
import AbelBarrier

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

def signCode (d : Lift K) (c : Dual K) : Code Reg := ⟨K,
  { c := d.phase c
    unit := d.phase_unit c
    zero := by simp [Lift.phase,d.zero]
    product := d.mult c }⟩

theorem signCode_proj (d : Lift K) (c : Dual K) : (signCode d c).proj=d.proj c := by
  apply LinearMap.ext;intro f
  rw [Code.proj,Lift.on_vec,Lift.on_vec]
  have h : (signCode d c).sign.phase 0=d.phase c := by
    funext x;rw [Lift.phase,AddChar.zero_apply,div_one];rfl
  rw [h];rfl

theorem signCode_inj (d : Lift K) : Function.Injective (signCode d) := by
  intro b c h
  by_contra e
  have g : d.proj b=d.proj c := by rw [← signCode_proj,← signCode_proj,h]
  apply d.nonzero c
  apply LinearMap.ext;intro f
  have k := d.disjoint f f e
  rw [g,bracket_self,Complex.ofReal_eq_zero] at k;exact (mass_zero _).mp k

theorem same_code (h : Inside s t) (e : t.group=s.group) : s=t :=
  inside_eq h (h.complete (by rw [e]))

theorem extend_code (d : Lift K) (h : s.group≤K) :
    ∃ c,Inside s (signCode d c) := by
  by_contra! e
  obtain ⟨f,n⟩ := s.active
  apply n
  rw [← d.recovers (s.proj f)]
  refine sum_eq_zero fun i _ => ?_
  rw [← signCode_proj]
  have k := (s.select (A:=(signCode d i).proj)
    (by rw [Code.leg_check];exact h)).resolve_left (mt inside_iff.mpr (e i))
  change (signCode d i).proj.comp s.proj f=0
  rw [k];rfl

theorem measured (d : Lift K) (k : s.group=K) : ∃ i,signCode d i=s := by
  obtain ⟨i,w⟩ := extend_code d k.le
  exact ⟨i,(same_code w k.symm).symm⟩

omit [Fintype Y] in
theorem read_codes (d : Lift K) (h : ∀ i,(V i).group=K) (k : Function.Injective V) :
    ∃ b : Y → Dual K,Function.Injective b ∧ (∀ i,signCode d (b i)=V i) := by
  choose b r using fun i => measured d (h i)
  exact ⟨b,fun i j e => k (by rw [← r,← r,e]),r⟩

theorem resolve_codes (iso : K≤perp K) (h : ∀ i,(V i).group=K) (k : Function.Injective V)
    (e : Fintype.card Y=Fintype.card K) :
    Resolution K V ∧ Schedule 2 (fun i => (V i).proj) := by
  obtain ⟨d⟩ := has_lift iso
  obtain ⟨b,t,g⟩ := read_codes d h k
  let q := Equiv.ofBijective b ((Fintype.bijective_iff_injective_and_card b).mpr
    ⟨t,by rw [e,AddChar.card_eq]⟩)
  have w (i) : (V i).proj=d.proj (q i) := by rw [← g,signCode_proj];rfl
  refine ⟨⟨h,fun f => ?_⟩,?_⟩
  · simp only [w];exact (q.sum_comp (fun i => d.proj i f)).trans (d.recovers _)
  simp only [w];exact (Schedule.measure d).reindex q

end

end Heptad
#print axioms Heptad.signCode_inj
#print axioms Heptad.extend_code
#print axioms Heptad.resolve_codes
