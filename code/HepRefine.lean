import HepMeasure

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

theorem child_test (e : s.group≤t.group) (h : ¬Inside s t) (g : Reg → ℂ) :
    t.proj (s.proj g)=0 := by
  have k := (s.select (A:=t.proj) (by rw [t.leg_check];exact e)).resolve_left (mt inside_iff.mpr h)
  change t.proj.comp s.proj g=0;rw [k];rfl

theorem resolve_parts (iso : K≤perp K) (e : s.group≤K)
    (h : ∀ i,(V i).group=K) (k : Function.Injective V)
    (g : ∀ i,Inside s (V i))
    (o : ∀ t : Code Reg,t.group=K → Inside s t → ∃ i,V i=t) : resolves s V := by
  obtain ⟨d⟩ := has_lift iso
  obtain ⟨b,m,u⟩ := read_codes d h k
  intro f
  calc
    _ = ∑ i,d.proj (b i) (s.proj f) := sum_congr rfl fun i _ => by
      rw [← signCode_proj,u,inside_iff.mp (g i)]
    _ = ∑ c∈univ.image b,d.proj c (s.proj f) := by rw [sum_image m.injOn]
    _ = ∑ c,d.proj c (s.proj f) := by
      refine sum_subset (subset_univ _) ?_
      intro c _ hc
      rw [← signCode_proj]
      apply child_test e
      intro w
      obtain ⟨i,r⟩ := o _ rfl w
      exact hc (mem_image.mpr ⟨_,mem_univ i,signCode_inj d ((u i).trans r)⟩)
    _ = _ := d.recovers _

theorem Inside.another (h : Inside s t) (e : s.group<t.group) :
    ∃ z : Code Reg,z.group=t.group ∧ Inside s z ∧ z≠t := by
  by_contra! k
  have r := resolve_parts (V:=fun _ : Unit => t) t.sign.iso e.le (fun _ => rfl)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => h)
    (fun u hu hv => ⟨(),(k u hu hv).symm⟩)
  have g : t.proj=s.proj := LinearMap.ext fun f => by simpa using r f
  exact e.ne (by rw [← s.leg_check,← t.leg_check,g])

abbrev Score := (Reg → ℂ) → ℝ

theorem execute_parts (iso : K≤perp K) (h : ∀ i,(V i).group=K)
    (k : Function.Injective V) (g : ∀ i,Inside s (V i)) {v : Y → Score}
    {ok : Op Reg Out → Prop} (p : ∀ i,Run 2 ok (V i).proj (v i)) :
    Run 2 ok s.proj (fun f => ∑ i,v i f) := by
  obtain ⟨d⟩ := has_lift iso
  obtain ⟨b,m,u⟩ := read_codes d h k
  refine Run.choose (Schedule.measure d) _ b m v (fun i => ?_)
  rw [← signCode_proj,u,show (V i).proj.comp s.proj=(V i).proj from
    LinearMap.ext (inside_iff.mp (g i))]
  exact p i

theorem Inside.refl (s : Code Reg) : Inside s s := fun _ h => h

theorem Inside.of_le {s t z : Code Reg} (f : Inside s z) (g : Inside t z)
    (e : s.group≤t.group) : Inside s t := by
  intro i hi
  obtain ⟨j,h,k⟩ := word_of t (lab i) (e hi.mem)
  rw [(f _ hi).unique (g _ h) k.symm];exact h

end

end Heptad
#print axioms Heptad.resolve_parts
#print axioms Heptad.Inside.another
#print axioms Heptad.execute_parts
