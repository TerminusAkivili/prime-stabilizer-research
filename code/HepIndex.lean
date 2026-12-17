import HepReindex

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

open SevenSieve (perm relabel moveBit permOK support)
open SevenSites (digits sites)

theorem split7 (ah : a<128) : ∑ i : Fin 7,bit a i*2^i.val=a := by
  rw [Fin.sum_univ_eq_sum_range (fun i => bit a i*2^i)]
  norm_num [Finset.sum_range_succ,bit];omega

theorem perm_pin (h : ∀ i : Fin 7,moveBit a i=(π i).val)
    : perm a b=pin π b := by
  rw [perm,at7,List.sum_ofFn]
  conv => rhs;rw [← split7 (pin_lt π b),← Equiv.sum_comp π]
  apply sum_congr rfl
  intro i _
  rw [h,← bin_val (n:=7),← bin_val (n:=7) (pin _ _),bin_pin,shuffle_at]

theorem realize_perm (h : permOK a=true) : ∃ π, relabel a=place π := by
  obtain ⟨π,p⟩ := perm_move h
  exact ⟨π,funext fun i => by rw [relabel,place,perm_pin p (b:=sh i),perm_pin p (b:=SevenFlags.clock i)]⟩

theorem indexed (h : l.length=n) : ∃ f : Fin n → ℕ,l=List.ofFn f := by
  subst n;exact ⟨l.get,(List.ofFn_get l).symm⟩

theorem column (f : Fin 7 → ℕ) (i : Fin 7) (j : ℕ) :
    bit (support (List.ofFn f) j) i=bit (f i) j := by
  have e := SevenSites.read (l:=List.ofFn f) List.length_ofFn j
  rw [List.map_ofFn,show ∀ w,digits w=List.ofFn fun i : Fin 7 => bit w i from fun _ => rfl] at e
  exact congrFun (List.ofFn_injective e) i

theorem sort_columns (h : l.length=7) (p : l.Perm m) :
    ∃ π,∀ j,pin π (support l j)=support m j := by
  obtain ⟨b,rfl⟩ := indexed (p.length_eq.symm.trans h)
  obtain ⟨a,rfl⟩ := indexed h
  obtain ⟨π,q⟩ := reorder p
  refine ⟨π,fun j => bin_inj (n:=7) (pin_lt _ _) (SevenSites.size List.length_ofFn j) ?_⟩
  rw [bin_pin]
  funext i
  obtain ⟨k,rfl⟩ := π.surjective i
  rw [shuffle_at,bin,bin,column,column,q]

theorem selected_perm (p : l.Perm (sites a b c)) (ha : a<128) (hb : b<128) (hc : c<128) :
    ∃ π,pin π a=support l 0 ∧ pin π b=support l 1 ∧ pin π c=support l 2 := by
  obtain ⟨π,q⟩ := sort_columns (by simp [sites]) p.symm
  obtain ⟨r,u,v⟩ := SevenSites.reconstruct _ _ _ ha hb hc
  exact ⟨π,r ▸ q 0,u ▸ q 1,v ▸ q 2⟩

end

end Heptad
#print axioms Heptad.realize_perm
#print axioms Heptad.sort_columns
#print axioms Heptad.selected_perm
