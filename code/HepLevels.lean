import HepPart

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
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def Valid (v : ℕ) := v∈levels ∨ v=1

def closed4 (v : ℕ) := v.testBit 0 && (v<2^16) &&
  (List.range 16).all fun i => (List.range 16).all fun j =>
    !(v.testBit i && v.testBit j) || v.testBit (i ^^^ j)

theorem Valid.properties (h : Valid v) : closed4 v=true := by
  have c : (1::levels).all closed4=true := by decide +kernel
  exact List.all_eq_true.mp c v (List.mem_cons.mpr h.symm)

theorem Valid.lt (h : Valid v) : v<2^16 := by
  have e := h.properties
  simp only [closed4,Bool.and_eq_true,decide_eq_true_eq] at e
  exact e.1.2

theorem Valid.id (h : Valid v) : keep v 0 := by
  have e := h.properties
  simp only [closed4,Bool.and_eq_true] at e
  exact ⟨by decide,e.1.1⟩

theorem Valid.add (h : Valid v) (a : keep v i) (b : keep v j) : keep v (i ^^^ j) := by
  have e := h.properties
  simp only [closed4,Bool.and_eq_true,List.all_eq_true,List.mem_range] at e
  have k := e.2 i a.1 j b.1
  exact ⟨xor16 a.1 b.1,by simpa [a.2,b.2] using k⟩

theorem full_level : full∈levels := by decide +kernel

theorem keep_full : keep full i ↔ i<16 := by
  refine ⟨And.left,fun e => ⟨e,?_⟩⟩
  exact (show ∀ i : Fin 16,full.testBit i.val=true by decide) ⟨_,e⟩

theorem keep_one (h : keep 1 i) : i=0 := by
  have t : ∀ i : Fin 16,Nat.testBit 1 i.val=true → i.val=0 := by decide
  exact t ⟨_,h.1⟩ h.2

theorem valid_parent (h : v∈levels) (e : u∈parents v) : Valid u := by
  have f : levels.all (fun v => (parents v).all fun u => u==1 || levels.contains u)=true :=
    by decide +kernel
  have z := List.all_eq_true.mp (List.all_eq_true.mp f _ h) _ e
  simpa only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,or_comm,Valid] using z

theorem mask_rule (h : r<16) (e : i<16) :
    (mask r).testBit i=true ↔ wt (r &&& i)%2=0 := by
  have q : ∀ r i : Fin 16,(mask r.val).testBit i.val=true ↔ wt (r.val &&& i.val)%2=0 :=
    by decide +kernel
  exact q ⟨_,h⟩ ⟨_,e⟩

theorem mask_lt (h : r<16) : mask r<2^16 :=
  (show ∀ i : Fin 16,mask i.val<2^16 by decide +kernel) ⟨_,h⟩

theorem parent_iff : u∈parents v ↔ u≠v ∧ ∃ r,r<16 ∧ mask r &&& v=u := by
  simp only [parents,kernels,List.mem_eraseDups,List.mem_filter,List.map_map,List.mem_map,
    Function.comp_def,bne_iff_ne,List.mem_range,and_comm]

theorem keep_mask (h : r<16) :
    keep (mask r &&& v) i ↔ keep v i ∧ wt (r &&& i)%2=0 := by
  by_cases k : i<16
  · simp only [keep,k,true_and,Nat.testBit_and,Bool.and_eq_true,mask_rule h k,and_comm]
  simp [keep,k]

theorem distinguish (h : u<2^16) (k : v<2^16) (e : ∀ i,keep u i ↔ keep v i) : u=v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases p : i<16
  · simpa [keep,p] using e i
  have g : 2^16≤(2:ℕ)^i := Nat.pow_le_pow_right (by decide) (le_of_not_gt p)
  rw [Nat.testBit_lt_two_pow (h.trans_le g),Nat.testBit_lt_two_pow (k.trans_le g)]

end

end Heptad
#print axioms Heptad.Valid.add
#print axioms Heptad.valid_parent
#print axioms Heptad.parent_iff
#print axioms Heptad.distinguish
