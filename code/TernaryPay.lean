import TernaryEdges

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

/-- An additional coordinate counts exceptional equatorial outputs. Its
proposed bound is identically zero and is checked at every terminal. -/
inductive Aim where
  | any | ref | phase | pos | neg | other
deriving DecidableEq

def read : Aim → Pay → ℕ
  | .any,p => p.any
  | .ref,p => p.ref
  | .phase,p => p.phase
  | .pos,p => p.pos
  | .neg,p => p.neg
  | .other,_ => 0

theorem pay_eq {a b : Pay} (h : (a==b)=true) : a=b := by
  cases a; cases b
  simpa [BEq.beq,instBEqPay.beq] using h

theorem read_add (i : Aim) (a b : Pay) :
    read i (a.add b)=read i a+read i b := by cases i <;> rfl

theorem read_best (i : Aim) (a b : Pay) :
    read i (a.best b)=max (read i a) (read i b) := by cases i <;> rfl

@[simp] theorem read_zero (i : Aim) : read i Pay.zero=0 := by cases i <;> rfl

def promise (q : Aim) (v : Node) (s : W r) := read q (score v.adaptive (code s))

theorem sum3 {M : Type} [AddCommMonoid M] (f : F → M) :
    ∑ t, f t=f 0+(f 1+f 2) := by
  change ∑ t : Fin 3, f t=_
  exact (Fin.sum_univ_three f).trans (add_assoc _ _ _)

theorem value_eq (q : Aim) (s : W r) (e : Edge)
    (len : e.a.length=r+1) (h : r+1≤12) :
    read q (value r (code s) e)=∑ t : F,promise q e.child (times e.a (sn s t)) := by
  rw [value]
  split
  · rename_i hz
    have z : ∀ j,score e.child.adaptive j=Pay.zero := by intro j; rw [eq_of_beq hz];simp [score,entry];rfl
    simp [promise,z]
  · rw [sum3]
    simp only [promise,read_add,← mul_code len h,code_sn]
    rfl

theorem best_ge (i : Aim) (f : Edge → Pay) {l : List Edge} {e : Edge} (he : e∈l) :
    read i (f e) ≤ read i (best l f) := by
  induction l with
  | nil => simp at he
  | cons a l ih =>
    change _ ≤ read i ((f a).best (best l f))
    rw [read_best]
    rcases List.mem_cons.mp he with h|h
    · exact le_max_of_le_left (by rw [h])
    · exact le_max_of_le_right (ih h)

theorem best_le (i : Aim) (f : Edge → Pay) {l : List Edge} {b : ℕ}
    (h : ∀ e∈l,read i (f e)≤b) : read i (best l f) ≤ b := by
  induction l with
  | nil => rw [show best [] f=Pay.zero by rfl,read_zero];omega
  | cons a l ih =>
    change read i ((f a).best (best l f))≤_
    rw [read_best]
    exact max_le (h _ (by simp)) (ih fun e he => h e (by simp [he]))

theorem sum_read (i : Aim) (a : ℕ) (r : ℕ) :
    read i (((List.range (3^r)).map (score a)).foldr Pay.add Pay.zero) =
      ∑ s : W r,read i (score a (code s)) := by
  have h (l : List ℕ) : read i ((l.map (score a)).foldr Pay.add Pay.zero) =
      (l.map (fun j => read i (score a j))).sum := by
    induction l with
    | nil => simp
    | cons j l ih => simp only [List.map_cons,List.foldr_cons,read_add,List.sum_cons,ih]
  rw [h,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Finset.sum_range]
  apply Fintype.sum_equiv (digits r)
  intro t
  change read i (score a t.val)=read i (score a (code (dig r t.val)))
  rw [code_dig t.isLt]

end

end Ternary
#print axioms Ternary.value_eq
#print axioms Ternary.sum_read
