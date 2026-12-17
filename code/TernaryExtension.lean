import TernaryMove

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

def sn {M : Type} (x : Fin r → M) (y : M) : Fin (r+1) → M :=
  Fin.snoc (α:=fun _ => M) x y

@[simp] theorem sn_low {M : Type} (x : Fin r → M) (y : M) (i : Fin r) :
    sn x y i.castSucc=x i := Fin.snoc_castSucc _ _ _

@[simp] theorem sn_last {M : Type} (x : Fin r → M) (y : M) :
    sn x y (Fin.last r)=y := Fin.snoc_last _ _

theorem sn_onto {M : Type} (t : Fin (r+1) → M) :
    ∃ x y, t=sn x y := by
  refine ⟨fun i => t i.castSucc,t (Fin.last r),?_⟩
  funext i
  exact Fin.lastCases (by simp) (fun j => by simp) i

theorem lin_sn {M : Type} [AddCommGroup M] [Module F M]
    (k : Fin r → M) (z : M) (x : W r) (t : F) :
    lin (sn k z) (sn x t)=lin k x+t • z := by
  rw [lin_apply,Fin.sum_univ_castSucc]
  simp [lin_apply]

theorem dot_sn (x y : W r) (t s : F) : dot (sn x t) (sn y s)=dot x y+t*s := by
  rw [dot,Fin.sum_univ_castSucc];simp [dot]

theorem below {a b m : ℕ} (ha : a<3^m) (hb : b<3^r) :
    a+3^m*b<3^(m+r) := by
  rw [pow_add]
  exact lt_of_lt_of_le (Nat.add_lt_add_right ha _) (by
    rw [add_comm,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hb)

theorem tr_low (x y : ℕ) {i : ℕ} (hi : i<r) :
    tr (x+3^r*y) i=tr x i := by
  obtain ⟨j,h⟩ := Nat.exists_eq_add_of_le hi
  rw [tr,tr,h,pow_add,pow_succ, mul_assoc,mul_assoc,Nat.add_mul_div_left _ _ (by positivity),
    Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero]

theorem tr_hi {x : ℕ} (h : x<3^r) (y i : ℕ) :
    tr (x+3^r*y) (r+i)=tr y i := by
  rw [tr,tr,pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt h,zero_add]

theorem dig_add {x : ℕ} (h : x<3^r) (y : ℕ) :
    dig (r+1) (x+3^r*y)=sn (dig r x) (y:F) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [sn_last]; exact (tr_hi h y 0).trans (tr_zero _)
  · rw [sn_low];exact tr_low x y j.isLt

theorem code_sn (x : W r) (y : F) : code (sn x y)=code x + 3^r*y.val := by
  have g := dig_add (code_lt x) y.val
  rw [dig_code,ZMod.natCast_zmod_val] at g
  rw [← g,code_dig (below (r:=1) (code_lt x) y.val_lt)]

theorem rows_sn {a : List ℕ} (h : a.length=r) (n v : ℕ) :
    rows n (r+1) (a++[v])=sn (rows n r a) (unpackV n v) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [sn_last,rows,atN,h]
  · simp only [sn_low,rows,Fin.val_castSucc,atN,List.getElem?_append_left (by omega : j.val<a.length)]

variable {k : Fin r → V n} {v : V n}

theorem Good.next (h : Good k) (q : Ahead k v) : Good (sn k v) := by
  refine ⟨?_,?_⟩
  · intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
    · simp [area_zero]
    · rw [sn_last,sn_low,area_flip,q.1,neg_zero]
    · simp [q.1]
    · simpa using h.1 a b
  · rw [injective_iff_map_eq_zero]
    intro s e
    obtain ⟨x,t,rfl⟩ := sn_onto s
    rw [lin_sn] at e
    have z : t=0 := by
      by_contra ne
      apply q.2
      refine ⟨-(t⁻¹ • x),?_⟩
      rw [map_neg,map_smul,eq_neg_of_add_eq_zero_left e,smul_neg,neg_neg,inv_smul_smul₀ ne]
    rw [z,zero_smul,add_zero] at e
    have w : x=0 := h.2 (e.trans (map_zero _).symm)
    rw [w,z]
    funext i;exact Fin.lastCases (by simp) (fun j => by simp) i

def baseRow (i : Fin r) : W r := Pi.single i 1

@[simp] theorem lin_row {M : Type} [AddCommGroup M] [Module F M]
    (k : Fin r → M) (i : Fin r) : lin k (baseRow i)=k i := by
  simp [lin_apply,baseRow,Pi.single_apply,ite_smul]

@[simp] theorem dot_row (x : W r) (i : Fin r) : dot (baseRow i) x=x i := by
  simp [dot,baseRow,Pi.single_apply]

end

end Ternary
#print axioms Ternary.Good.next
#print axioms Ternary.code_sn
