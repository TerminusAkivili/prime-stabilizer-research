import TernaryProof
import AbelMass

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

abbrev F := ZMod 3
abbrev W (s : ℕ) := Fin s → F
abbrev V (s : ℕ) := W s × W s
def tr (x i : ℕ) : F := ↑(x/3^i)
def dig (k x : ℕ) : W k := fun i => tr x i.val

theorem tr_succ (a i : ℕ) : tr a (i+1)=tr (a/3) i := by
  rw [tr,tr,Nat.div_div_eq_div_mul,pow_succ']

theorem tr_zero (x : ℕ) : tr x 0 = x := by simp [tr]

theorem dig_inj {x y : ℕ} (hx : x < 3^d) (hy : y < 3^d) (e : dig d x=dig d y) :
    x=y := by
  induction d generalizing x y with
  | zero => simp at hx hy; omega
  | succ d ih =>
    have z := congrArg ZMod.val (congrFun e 0)
    change (tr x 0).val=(tr y 0).val at z
    rw [tr_zero,tr_zero,ZMod.val_natCast,ZMod.val_natCast] at z
    have h : dig d (x/3)=dig d (y/3) := by
      funext i
      simpa only [dig,Fin.val_succ,tr_succ] using congrFun e i.succ
    rw [pow_succ'] at hx hy
    have := ih (Nat.div_lt_of_lt_mul hx) (Nat.div_lt_of_lt_mul hy) h
    omega

def digits (d : ℕ) : Fin (3^d) ≃ W d :=
  Equiv.ofBijective (fun i => dig d i.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x y h => Fin.ext (dig_inj x.isLt y.isLt h),by simp [W,F]⟩)

def code (x : W d) := ((digits d).symm x).val
theorem code_lt (x : W d) : code x < 3^d := ((digits d).symm x).isLt
@[simp] theorem dig_code (x : W d) : dig d (code x)=x := (digits d).apply_symm_apply _
theorem code_dig {x : ℕ} (h : x < 3^d) : code (dig d x)=x :=
  congrArg Fin.val ((digits d).symm_apply_apply ⟨x,h⟩)

@[simp] theorem dig_zero (d : ℕ) : dig d 0=0 := by ext; simp [dig,tr]
@[simp] theorem code_zero (d : ℕ) : code (0 : W d)=0 :=
  (dig_zero d) ▸ code_dig (d:=d) (x:=0) (by positivity)

def raw (x i : ℕ) := x/64^i%64
def slot (x i : ℕ) : F := raw x i
def lanes (d x : ℕ) : W d := fun i => slot x i.val
def fits (k x : ℕ) : Prop := ∀ i, raw x i ≤ k

theorem raw_step (x i : ℕ) : raw x (i+1)=raw (x/64) i := by
  rw [raw,raw,Nat.div_div_eq_div_mul,pow_succ']

theorem raw_zero (x : ℕ) : raw x 0=x%64 := by simp [raw]

theorem push_raw {a : ℕ} (ha : a<64) (x i : ℕ) :
    raw (a+64*x) (i+1)=raw x i := by
  rw [raw_step,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt ha,zero_add]

theorem push_fits {a k x : ℕ} (ha : a ≤ k) (hk : k < 64) (hx : fits k x) :
    fits k (a+64*x) := by
  intro i
  cases i with
  | zero => rw [raw_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (ha.trans_lt hk)]; exact ha
  | succ i => rw [push_raw (ha.trans_lt hk)]; exact hx i

theorem wide_fits (d x : ℕ) : fits 2 (wide d x) := by
  induction d generalizing x with
  | zero => intro i; simp [wide,raw]
  | succ d ih => exact push_fits (by omega) (by decide) (ih (x/3))

theorem raw_wide {i : ℕ} (hi : i<d) (x : ℕ) : raw (wide d x) i=x/3^i%3 := by
  induction d generalizing x i with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero => simp only [wide,raw_zero,Nat.add_mul_mod_self_left,pow_zero,Nat.div_one];omega
    | succ i =>
      rw [wide,push_raw (by omega),ih (by omega),Nat.div_div_eq_div_mul,pow_succ']

theorem lanes_wide (d x : ℕ) : lanes d (wide d x)=dig d x := by
  funext i
  simp only [lanes,dig,slot,tr,raw_wide i.isLt,ZMod.natCast_mod]

theorem small_lt (d x : ℕ) : small d x < 3^d := by
  induction d generalizing x with
  | zero => simp [small]
  | succ d ih =>
    rw [small,pow_succ']
    have := ih (x/64)
    omega

theorem dig_small (d x : ℕ) : dig d (small d x)=lanes d x := by
  funext i
  induction d generalizing x with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [dig,Fin.val_zero,tr_zero,small,lanes,slot,raw_zero]
      rw [← ZMod.natCast_mod _ 3,Nat.add_mul_mod_self_left,ZMod.natCast_mod,ZMod.natCast_mod]
    · simp only [dig,Fin.val_succ,tr_succ,small,lanes,slot,raw_step]
      rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)),zero_add]
      exact ih (x/64) j

theorem small_code (d x : ℕ) : small d x=code (lanes d x) := by
  rw [← dig_small,code_dig (small_lt _ _)]

theorem allN_get {n : ℕ} {p : ℕ → Bool} (h : allN n p=true) {i : ℕ} (hi : i<n) :
    p i=true := List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem atN_mem {a : List ℕ} {i : ℕ} (hi : i<a.length) : atN a i ∈ a := by
  rw [atN,List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

end

end Ternary
#print axioms Ternary.digits
#print axioms Ternary.dig_small
