import HepFork
import SevenPaths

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

def changeWord (x : Bool) (a : ℕ) := if x then neg a else a

def cutList (l : Labels) (v d : ℕ) :=
  (List.range l.length).filterMap fun i =>
    if v.testBit i then some (changeWord (d.testBit i) l[i]!) else none

theorem part_eq (g : Index G) (v d : ℕ) :
    part G v d=cutList G v d := by rw [cutList,g.size];rfl

theorem cut_cons (a : ℕ) (l : Labels) (v d : ℕ) :
    cutList (a::l) v d=if v%2=0 then cutList l (v/2) (d/2)
    else (if d%2=0 then a else neg a)::cutList l (v/2) (d/2) := by
  simp only [cutList,List.length_cons,List.range_succ_eq_map,List.filterMap_cons,List.filterMap_map,
    Function.comp_def,Nat.testBit_succ,List.getElem!_cons_succ,Nat.testBit_zero,decide_eq_true_eq]
  rcases Nat.mod_two_eq_zero_or_one v with u|u <;>
    rcases Nat.mod_two_eq_zero_or_one d with h|h <;> simp [u,h,changeWord]

theorem cut_key (l : Labels) (v d : ℕ) :
    ((cutList l v d).map atom).sum=key (tokens l) v d := by
  induction l generalizing v d with
  | nil => rfl
  | cons a l ih =>
    rw [cut_cons]
    simp only [tokens,List.map_cons,key,beq_iff_eq] at ih ⊢
    split_ifs <;> simp [ih]

theorem cut_nd (b : ∀ a∈l,a<32768) (v d : ℕ) :
    ((cutList l v d).map lab).Sublist (l.map lab) := by
  induction l generalizing v d with
  | nil => exact .slnil
  | cons a l ih =>
    specialize ih (fun i h => b _ (.tail _ h)) (v/2) (d/2)
    rw [cut_cons,List.map_cons]
    split
    · exact ih.cons _
    split <;> rw [List.map_cons]
    · exact ih.cons₂ _
    rw [(neg_spec (b a (.head _))).2.1];exact ih.cons₂ _

theorem Index.nd_part (g : Index G) (v d : ℕ) : ((part G v d).map lab).Nodup := by
  rw [part_eq g];exact g.nd.sublist (cut_nd g.bound v d)

def keep (v i : ℕ) := i<16 ∧ v.testBit i=true

theorem in_part : a∈part G v d ↔
    ∃ i,keep v i ∧ changeWord (d.testBit i) G[i]! = a := by
  have z (x : Bool) (b : ℕ) : (if x then some b else none)=some a ↔ x=true ∧ b=a := by
    cases x <;> simp
  simp only [part,List.mem_filterMap,List.mem_range,changeWord,z,keep,and_assoc]

theorem in_plain : a∈part G v 0 ↔ ∃ i,keep v i ∧ G[i]! = a := by
  simp [in_part,changeWord]

def valueKey (s : Code Reg) := ∑ a∈marked s,atom a

theorem Fits.key (p : Fits s l) : valueKey s=(l.map atom).sum := by
  rw [← List.sum_toFinset _ p.nd,p.set];rfl

theorem Fits.part_key (p : Fits s (part G v d)) (g : Index G) :
    valueKey s=SevenFlags.key (tokens G) v d := by
  rw [p.key,part_eq g,cut_key]

end

end Heptad
#print axioms Heptad.cut_key
#print axioms Heptad.Index.nd_part
#print axioms Heptad.Fits.part_key
