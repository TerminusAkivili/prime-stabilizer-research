import HepBatch
import SevenFirstAudit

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

def atSite (a j : ℕ) (i : Fin 7) : ℕ := if digit a i=j then 1 else 0
def census (a j : ℕ) := ∑ i,atSite a j i

theorem local_count (a : ℕ) (i : Fin 7) :
    atSite a 3 i=bit (sh a) i*bit (clock a) i ∧
    atSite a 1 i+atSite a 3 i=bit (sh a) i ∧
    atSite a 2 i+atSite a 3 i=bit (clock a) i ∧
    atSite a 0 i+atSite a 1 i+atSite a 2 i+atSite a 3 i=1 := by
  have e : ∀ x y : Fin 2,
      let d := fun j : ℕ => if x.val+2*y.val=j then 1 else 0
      d 3=x.val*y.val ∧ d 1+d 3=x.val ∧ d 2+d 3=y.val ∧ d 0+d 1+d 2+d 3=1 := by decide
  exact e ⟨_,bit_bound _ _⟩ ⟨_,bit_bound _ _⟩

theorem site_counts (a : ℕ) :
    census a 3=wt (sh a &&& clock a) ∧
    census a 1+census a 3=wt (sh a) ∧ census a 2+census a 3=wt (clock a) ∧
    census a 0+census a 1+census a 2+census a 3=7 := by
  have d (b : ℕ) : ∑ i : Fin 7,bit b i=wt b := by rw [← count7];simp only [count,bin_val]
  unfold census
  refine ⟨?_,?_,?_,?_⟩
  · rw [← bit_weight];exact sum_congr rfl fun i _ => (local_count a i).1
  · rw [← sum_add_distrib,← d]
    exact sum_congr rfl fun i _ => (local_count a i).2.1
  · rw [← sum_add_distrib,← d]
    exact sum_congr rfl fun i _ => (local_count a i).2.2.1
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  exact (sum_congr rfl fun i _ => (local_count a i).2.2.2).trans (by simp)

theorem census_letters (a : ℕ) : letters a=(census a 1,census a 3,census a 2) := by
  obtain ⟨e,p,q,_⟩ := site_counts a
  unfold sh at *
  simp only [letters,← p,← q,← e,Nat.add_sub_cancel]

theorem census_eq (e : letters a=letters b) (i : ℕ) : census a i=census b i := by
  rw [census_letters,census_letters,Prod.mk.injEq,Prod.mk.injEq] at e
  by_cases k : i<4
  · have t := (site_counts a).2.2.2
    have u := (site_counts b).2.2.2
    interval_cases i <;> omega
  have z (a : ℕ) (j : Fin 7) : atSite a i j=0 := if_neg (by have := digit_lt a j;omega)
  simp only [census,z]

theorem match_letters (e : letters a=letters b) :
    ∃ π,pin π (sh a)=sh b ∧ pin π (clock a)=clock b := by
  let f (a : ℕ) (i : Fin 7) := digit a i
  have t (a i) : (List.ofFn (f a)).count i=census a i := by
    rw [count_list,List.map_ofFn,List.sum_ofFn];rfl
  have k : (List.ofFn (f a)).Perm (List.ofFn (f b)) := List.perm_iff_count.mpr fun i =>
    by rw [t,t,census_eq e]
  obtain ⟨π,h⟩ := reorder k
  refine ⟨π,?_,?_⟩ <;>
    apply bin_inj (n:=7) (pin_lt _ _) (Nat.mod_lt _ (by decide : 0<128)) <;>
    rw [bin_pin] <;> funext i <;> obtain ⟨j,rfl⟩ := π.surjective i <;>
    rw [shuffle_at,bin,bin] <;> apply congrArg Nat.cast <;>
    have p := h j <;> norm_num [f,digit,bit,sh,SevenFlags.shift,clock] at p ⊢ <;> omega

end

end Heptad
#print axioms Heptad.census_letters
#print axioms Heptad.match_letters
