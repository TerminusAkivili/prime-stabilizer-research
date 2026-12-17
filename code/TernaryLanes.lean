import TernaryDigits

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

variable {x y b c : ℕ}

theorem fits.tail (h : fits b x) : fits b (x/64) :=
  fun i => by rw [← raw_step]; exact h _

theorem raw_add (hx : fits b x) (hy : fits c y) (h : b+c<64) (i : ℕ) :
    raw (x+y) i=raw x i+raw y i := by
  induction i generalizing x y with
  | zero =>
    have t : raw x 0+raw y 0<64 := lt_of_le_of_lt (Nat.add_le_add (hx 0) (hy 0)) h
    rw [raw_zero,raw_zero] at t
    rw [raw_zero,raw_zero,raw_zero,Nat.add_mod,Nat.mod_eq_of_lt t]
  | succ i ih =>
    have t : raw x 0+raw y 0<64 := lt_of_le_of_lt (Nat.add_le_add (hx 0) (hy 0)) h
    rw [raw_zero,raw_zero] at t
    rw [raw_step,raw_step,raw_step,Nat.add_div_eq_of_add_mod_lt t,ih hx.tail hy.tail]

theorem fits.add (hx : fits b x) (hy : fits c y) (h : b+c<64) : fits (b+c) (x+y) := by
  intro i
  rw [raw_add hx hy h]
  exact Nat.add_le_add (hx _) (hy _)

theorem slot_add (hx : fits b x) (hy : fits c y) (h : b+c<64) (i : ℕ) :
    slot (x+y) i = slot x i+slot y i := by simp only [slot,raw_add hx hy h,Nat.cast_add]

theorem fits.twice (hx : fits 2 x) : fits 4 (2*x) := by
  rw [two_mul]; exact hx.add hx (by decide)

theorem slot_twice (hx : fits 2 x) (i : ℕ) : slot (2*x) i=2*slot x i := by
  rw [two_mul,slot_add hx hx (by decide),two_mul]

theorem four (hx : fits 2 x) (a : ℕ) : fits 4 (a%3*x) := by
  rcases show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega with h|h|h
  · intro i; simp [h,raw]
  · rw [h,one_mul]; exact fun i => (hx i).trans (by decide)
  · rw [h]; exact hx.twice

theorem slot_prod (hx : fits 2 x) (a i : ℕ) :
    slot (a%3*x) i=a*slot x i := by
  rw [← ZMod.natCast_mod a 3]
  rcases show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega with h|h|h
  · simp [h,slot,raw]
  · simp [h]
  · rw [h,slot_twice hx]; norm_num

variable {a : List ℕ}
def Clean (a : List ℕ) := ∀ t ∈ a, fits 2 t

theorem mix_fits (ha : Clean a) (h : a.length ≤ 12) (x : ℕ) :
    fits (4*a.length) (mix x a) := by
  induction a generalizing x with
  | nil => intro i; simp [mix,raw]
  | cons t a ih =>
    have u := ih (fun z hz => ha z (List.mem_cons_of_mem _ hz)) (by simp at h; omega) (x/3)
    rw [mix,List.length_cons,show 4*(a.length+1)=4+4*a.length by omega]
    exact (four (ha t (by simp)) x).add u (by simp at h; omega)

theorem slot_mix (ha : Clean a) (e : a.length=r) (h : r ≤ 12) (x i : ℕ) :
    slot (mix x a) i = ∑ j : Fin r, dig r x j * slot (atN a j) i := by
  subst r
  induction a generalizing x with
  | nil => simp [mix,slot,raw]
  | cons t a ih =>
    have u : Clean a := fun z hz => ha z (List.mem_cons_of_mem _ hz)
    have v := ha t (by simp)
    rw [mix,slot_add (four v x) (mix_fits u (by simp at h;omega) _) (by simp at h;omega),
      slot_prod v,ih u (x/3) (by simp at h;omega),List.length_cons,Fin.sum_univ_succ]
    simp only [dig,Fin.val_zero,tr_zero,Fin.val_succ,tr_succ,atN,List.getElem?_cons_zero,
      Option.getD_some,List.getElem?_cons_succ]

theorem column_fit (a : List ℕ) (j : ℕ) : fits 2 (column j a) := by
  induction a with
  | nil => intro i; simp [column,raw]
  | cons t a ih => exact push_fits (by omega) (by decide) ih

theorem slot_col (a : List ℕ) (j i : ℕ) (hi : i<a.length) :
    slot (column j a) i=tr (atN a i) j := by
  induction a generalizing i with
  | nil => simp at hi
  | cons t a ih =>
    cases i with
    | zero =>
      rw [slot,column,raw_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega),
        ZMod.natCast_mod];rfl
    | succ i =>
      rw [slot,column,push_raw (by omega)]
      exact ih i (by simpa using hi)

theorem atN_map {f : ℕ → ℕ} {i : ℕ} (h : i<a.length) :
    atN (a.map f) i=f (atN a i) := by simp [atN,List.getElem?_map,List.getElem?_eq_getElem h]

theorem atN_range {i k : ℕ} (h : i<k) : atN (List.range k) i=i := by
  simp [atN,List.getElem?_range h]

theorem cols_clean (k : ℕ) (a : List ℕ) : Clean (cols k a) := by
  intro z hz
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
  exact column_fit _ _

def dot (u v : W r) : F := ∑ i, u i * v i

def times (a : List ℕ) (v : W r) : W r :=
  fun i => dot (dig r (atN a i)) v

theorem mul_times (e : a.length=r) (h : r≤12) (x : ℕ) :
    dig r (mul r (cols r a) x) = times a (dig r x) := by
  rw [mul,dig_small]
  funext i
  rw [lanes,slot_mix (cols_clean r a) (show (cols r a).length=r by simp [cols]) h,
    times,dot]
  apply sum_congr rfl
  intro j _
  rw [cols,atN_map (by simp),atN_range j.isLt,slot_col a _ _ (by rw [e]; exact i.isLt),mul_comm]
  rfl

theorem mul_code (e : a.length=r) (h : r≤12) (s : W r) :
    mul r (cols r a) (code s)=code (times a s) := by
  rw [← code_dig (d:=r) (x:=mul r _ _) (small_lt _ _),mul_times e h,dig_code]

end

end Ternary
#print axioms Ternary.slot_mix
#print axioms Ternary.mul_code
