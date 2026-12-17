import HepHyper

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

open SevenFlags (mask)

theorem count4 (h : w<16) : count (bin 4 w)=wt w := by
  simp only [count,bin_val,Fin.sum_univ_eq_sum_range,sum_range_succ,wt]
  rw [bit_out (n:=4) h (show 4≤4 by decide),bit_out (n:=4) h (show 4≤5 by decide),
    bit_out (n:=4) h (show 4≤6 by decide)]
  simp

def Index.slots (g : Index G) : Space 4 →+ Label Reg where
  toFun i := lab G[num i]!
  map_zero' := by rw [← bin_zero 4,num_bin (by decide),g.id,lab,tag_zero]
  map_add' i j := by rw [num_add];exact (g.plus _ (num_lt i) _ (num_lt j)).1

theorem Index.functional (g : Index G) (p : Label Reg) :
    ∃ r,r<16 ∧ ∀ i<16,skew p (lab G[i]!)=1 ↔ wt (r &&& i)%2=0 := by
  obtain ⟨x,k⟩ := (freq_bij 4).2 ((skew p).compAddMonoidHom g.slots)
  obtain ⟨r,e,rfl⟩ := onto x
  refine ⟨r,e,fun i hi => ?_⟩
  have t : χ (dot (bin 4 r) (bin 4 i))=skew p (lab G[num (bin 4 i)]!) :=
    DFunLike.congr_fun k (bin 4 i)
  rw [num_bin (n:=4) hi,dot_bin,count4 (lt_of_le_of_lt Nat.and_le_right hi)] at t
  rw [← t,chi_eq]

theorem Fits.proper (p : Fits t (part G v 0)) (g : Index G)
    (d : s.group<t.group) (k : Valid v) : v∈levels := by
  rcases k with h|rfl
  · exact h
  exfalso
  apply d.not_ge
  intro x hx
  obtain ⟨i,j,rfl⟩ := p.slots hx
  rw [keep_one j,g.id,lab,tag_zero];exact s.group.zero_mem

theorem separator (e : p∉H) : ∃ w∈perp H,skew w p≠1 := by
  by_contra! n
  exact e (by rw [← AbelPauli.twice H];exact fun w => n w)

theorem Fits.descend (p : Fits t (part G v 0)) (g : Index G) (k : v∈levels)
    (h : Inside s t) (d : s.group<t.group) :
    ∃ u∈parents v,∃ z,Fits z (part G u 0) ∧ Inside s z ∧ Edge z.group t.group ∧ Inside z t := by
  have pos : ∃ x∈t.group,x∉s.group := by by_contra! n;exact d.not_ge (fun x => n x)
  obtain ⟨x,hx,ex⟩ := pos
  obtain ⟨w,hw,ne⟩ := separator ex
  obtain ⟨r,hr,m⟩ := g.functional w
  let u := mask r &&& v
  have b : u∈parents v := by
    refine parent_iff.mpr ⟨?_,r,hr,rfl⟩
    intro e
    obtain ⟨i,j,q⟩ := p.slots hx
    apply ne;rw [← q,m _ j.1]
    exact ((keep_mask hr).mp (show keep u i by rw [e];exact j)).2
  obtain ⟨z,c⟩ := g.plain (valid_parent k b)
  obtain ⟨sub,y⟩ := p.edge c g k b
  refine ⟨u,b,z,c,h.of_le sub ?_,y,sub⟩
  intro a ha
  obtain ⟨i,j,rfl⟩ := p.slots (h.le ha)
  rw [c.kept g j.1]
  exact (keep_mask hr).mpr ⟨j,(m _ j.1).mp (mem_perp.mp hw _ ha)⟩

theorem Fits.locate {t : Code Reg} {v : ℕ} (p : Fits t (part G v 0)) (g : Index G) (k : Valid v)
    (h : Inside s t) : ∃ u,Valid u ∧ Fits s (part G u 0) := by
  by_cases e : t.group=s.group
  · exact ⟨v,k,(same_code h e).symm ▸ p⟩
  have d := lt_of_le_of_ne h.le (Ne.symm e)
  have b := p.proper g d k
  obtain ⟨u,m,z,q,r,c,_⟩ := p.descend g b h d
  exact q.locate g (valid_parent b m) r
termination_by Fintype.card t.group
decreasing_by exact count_strict c.lt

end

end Heptad
#print axioms Heptad.Index.functional
#print axioms Heptad.Fits.descend
#print axioms Heptad.Fits.locate
