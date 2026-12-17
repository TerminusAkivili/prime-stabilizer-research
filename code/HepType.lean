import HepCounts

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

open SevenFlags (clock)

def Axis (a : ℕ) := 0<a ∧ a<16384

theorem type_mem {x y z : ℕ} : (x,y,z)∈types ↔ 0<x+y+z ∧ x+y+z≤7 := by
  simp only [types,List.mem_flatMap,List.mem_range,List.mem_filter,List.mem_map,bne_iff_ne,
    Prod.mk.injEq]
  constructor
  · rintro ⟨i,h,j,k,t,⟨g,n⟩,rfl,rfl,rfl⟩;omega
  rintro ⟨h,k⟩
  exact ⟨x,by omega,y,by omega,z,⟨by omega,by omega⟩,rfl,rfl,rfl⟩

theorem letters_mod (a : ℕ) : letters (a%16384)=letters a := by
  obtain ⟨e,q⟩ := sh_mod a
  unfold sh at e;simp only [letters,e,q]

theorem letter_eq (h : lab a=lab b) : letters a=letters b := by
  rw [← letters_mod a,lab_eq.mp h,letters_mod]

theorem place_letters (π : Perm) (a : ℕ) : letters (place π a)=letters a := by
  obtain ⟨e,q,_⟩ := place_fields π a
  unfold sh at e
  simp only [letters,e,q,pin_and,pin_wt]

theorem Axis.ne (h : Axis a) : lab a≠0 :=
  fun k => h.1.ne' ((Nat.mod_eq_of_lt h.2).symm.trans (lab_zero.mp k))

theorem Axis.type (h : Axis a) : letters a∈types := by
  rw [census_letters,type_mem]
  obtain ⟨_,m,n,e⟩ := site_counts a
  refine ⟨?_,by omega⟩
  by_contra k
  have t (v : ℕ) (b : v<128) (q : wt v=0) : v=0 := by
    by_contra w;exact (SevenSites.wt_pos b w).ne q.symm
  have f : sh a=0 := t _ (Nat.mod_lt _ (by decide : 0<128)) (by omega)
  have g : clock a=0 := t _ (Nat.mod_lt _ (by decide : 0<128)) (by omega)
  apply h.ne
  rw [lab_zero];unfold sh SevenFlags.shift clock at *;omega

theorem match_lab (h : letters a=letters b) : ∃ π,lab (place π a)=lab b := by
  obtain ⟨π,e,k⟩ := match_letters h
  refine ⟨π,?_⟩
  have y := (place_fields π a).1.trans e
  have z := (place_fields π a).2.1.trans k
  rw [lab_eq];unfold sh SevenFlags.shift clock at *;omega

theorem word_at (k : b₀∈types) : Axis (word b₀ 0) ∧ letters (word b₀ 0)=b₀ := by
  have e : ∀ t∈types,0<word t 0 ∧ word t 0<16384 ∧ letters (word t 0)=t := by decide +kernel
  exact ⟨⟨(e _ k).1,(e _ k).2.1⟩,(e _ k).2.2⟩

theorem Axis.represent (k : Axis a) :
    ∃ π,place π (word (letters a) 0)=a ∧ place π (word (letters a) 1)=a+16384 := by
  obtain ⟨b,c⟩ := word_at k.type
  obtain ⟨π,q⟩ := match_lab c
  have g := (place_low π b.2).2
  rw [lab_eq,Nat.mod_eq_of_lt g,Nat.mod_eq_of_lt k.2] at q
  have w : word (letters a) 1=word (letters a) 0+16384 := by simp [word]
  refine ⟨π,q,?_⟩
  rw [w,place,(sh_up _).1,(sh_up _).2]
  rw [place] at q
  omega

theorem types_nd : types.Nodup := by decide +kernel

end

end Heptad
#print axioms Heptad.Axis.type
#print axioms Heptad.Axis.represent
#print axioms Heptad.types_nd
