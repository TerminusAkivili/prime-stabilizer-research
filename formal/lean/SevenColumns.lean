/- Normalize pairs of additional rows on the six-site core. A column
combines two two-bit Pauli labels. The last site is distinguished. -/
import SevenComplete
namespace SevenColumns

def row (r x : ℕ) := if r == 1 then x%4 else if r == 2 then x/4 else x%4 ^^^ (x/4)
def matrices : List (ℕ × ℕ) := [(1,2),(1,3),(2,1),(2,3),(3,1),(3,2)]
def transform (m : ℕ × ℕ) (x : ℕ) := row m.1 x + 4*row m.2 x
def cases7 : List ℕ := [0,4,8,12,9]
def matrix (t : ℕ) :=
  (matrices.find? fun m => cases7.contains (transform m t)).getD (1,2)
def act (t x : ℕ) := transform (matrix t) x
def cross (x : ℕ) := ((x%2)*(x/8%2)+(x/2%2)*(x/4%2))%2
def pol (a b : ℕ) := cross (a ^^^ b) ^^^ cross a ^^^ cross b
def dom := List.range 16

set_option maxHeartbeats 0
set_option maxRecDepth 150000
theorem select (t : ℕ) (ht : t < 16) :
    matrix t ∈ matrices ∧ act t t ∈ cases7 := by
  have q : dom.all (fun t => matrices.contains (matrix t) && cases7.contains (act t t)) = true :=
    by decide +kernel
  simpa only [Bool.and_eq_true,List.contains_iff_mem] using
    (List.all_eq_true.mp q _ (List.mem_range.mpr ht))

theorem lin {t x y : ℕ} (ht : t < 16) (hx : x < 16) (hy : y < 16) :
    act t (x ^^^ y) = act t x ^^^ act t y := by
  have q : dom.all (fun t => dom.all fun x => dom.all fun y =>
      act t (x ^^^ y) == (act t x ^^^ act t y)) = true := by decide +kernel
  simp only [dom,List.all_eq_true,List.mem_range,beq_iff_eq] at q
  exact q t ht x hx y hy

theorem polar {t x y : ℕ} (ht : t < 16) (hx : x < 16) (hy : y < 16) :
    pol (x ^^^ y) t = pol x t ^^^ pol y t := by
  have q : dom.all (fun t => dom.all fun x => dom.all fun y =>
      pol (x ^^^ y) t == (pol x t ^^^ pol y t)) = true := by decide +kernel
  simp only [dom,List.all_eq_true,List.mem_range,beq_iff_eq] at q
  exact q t ht x hx y hy

theorem pres {t x : ℕ} (ht : t < 16) (hx : x < 16) :
    act t x < 16 ∧ cross (act t x) = cross x := by
  have q : dom.all (fun t => dom.all fun x =>
      decide (act t x < 16 ∧ cross (act t x) = cross x)) = true := by decide +kernel
  simp only [dom,List.all_eq_true,List.mem_range,decide_eq_true_eq] at q
  exact q t ht x hx

theorem reindex {t r : ℕ} (ht : t < 16) (hr : r ∈ [1,2,3]) :
    ∃ s ∈ ([1,2,3] : List ℕ), ∀ x < 16, row r (act t x) = row s x := by
  have q : dom.all (fun t => [1,2,3].all fun r => [1,2,3].any fun s =>
      dom.all fun x => row r (act t x) == row s x) = true := by decide +kernel
  simp only [dom,List.all_eq_true,List.any_eq_true,List.mem_range,beq_iff_eq] at q
  exact q t ht r hr

theorem row_ne {r x y : ℕ} (hr : r ∈ [1,2,3]) (hx : x < 16) (hy : y < 16)
    (h : row r x ≠ row r y) : row r (x ^^^ y) ≠ 0 := by
  have q : [1,2,3].all (fun r => dom.all fun x => dom.all fun y =>
      decide (row r x ≠ row r y → row r (x ^^^ y) ≠ 0)) = true := by decide +kernel
  simp only [dom,List.all_eq_true,List.mem_range,decide_eq_true_eq] at q
  exact q r hr x hx y hy h

def xs (l : List ℕ) := l.foldr (· ^^^ ·) 0
def small (l : List ℕ) := ∀ a ∈ l, a < 16

theorem xs_lt {l : List ℕ} (h : small l) : xs l < 16 := by
  induction l with
  | nil => decide
  | cons x l ih =>
    exact Nat.xor_lt_two_pow (n := 4) (h x (.head _))
      (ih fun a ha => h a (.tail _ ha))

theorem xor_map {l : List ℕ} {f : ℕ → ℕ} (h : small l) (hz : f 0 = 0)
    (ha : ∀ x < 16, ∀ y < 16, f (x ^^^ y) = f x ^^^ f y) :
    xs (l.map f) = f (xs l) := by
  induction l with
  | nil => exact hz.symm
  | cons x l ih =>
    have k : small l := fun a m => h a (.tail _ m)
    change f x ^^^ xs (l.map f) = f (x ^^^ xs l)
    rw [ha x (h x (.head _)) _ (xs_lt k),ih k]

theorem xs_perm {l r : List ℕ} (h : l.Perm r) : xs l = xs r := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (x ^^^ ·) ih
  | swap a b l =>
    change b ^^^ (a ^^^ xs l) = a ^^^ (b ^^^ xs l)
    rw [← Nat.xor_assoc,Nat.xor_comm b a,Nat.xor_assoc]
  | trans _ _ h k => exact h.trans k

theorem xs_pair (l : List ℕ) (f g : ℕ → ℕ) :
    xs (l.map fun x => f x ^^^ g x) = xs (l.map f) ^^^ xs (l.map g) := by
  induction l with
  | nil => simp [xs]
  | cons x l ih =>
    change (f x ^^^ g x) ^^^ xs (l.map fun x => f x ^^^ g x) =
      (f x ^^^ xs (l.map f)) ^^^ (g x ^^^ xs (l.map g))
    rw [ih]
    ac_rfl

theorem const_six (l : List ℕ) (n : l.length = 6) (p : ℕ) :
    xs (l.map fun _ => p) = 0 := by
  have h : l.map (fun _ => p) = List.replicate 6 p := by rw [List.map_const',n]
  rw [h]
  simp [xs,List.replicate_succ,Nat.xor_self]

def trans (p : ℕ) (l : List ℕ) := l.map (· ^^^ p)

theorem translate {l : List ℕ} {p : ℕ} (hl : small l) (n : l.length = 6)
    (hp : p < 16) (h : xs l = 0) :
    xs (trans p l) = 0 ∧ xs ((trans p l).map cross) = xs (l.map cross) := by
  constructor
  · have k := xs_pair l id (fun _ => p)
    simp only [id_eq,List.map_id,const_six l n,h,Nat.xor_zero] at k
    exact k
  · have eq : (trans p l).map cross =
        l.map (fun x => (cross x ^^^ cross p) ^^^ pol x p) := by
      simp only [trans,List.map_map,Function.comp_def]
      refine List.map_congr_left fun x _ => ?_
      have z (m n : ℕ) : m = n ^^^ (m ^^^ n) := by
        rw [Nat.xor_comm n, Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
      rw [pol,Nat.xor_assoc (cross (x ^^^ p)) (cross x) (cross p)]
      exact z _ _
    rw [eq,xs_pair,xs_pair,const_six l n]
    have hh := xor_map (f := fun x => pol x p) hl
      (by simp [pol,cross]) (fun _ hx _ hy => polar hp hx hy)
    rw [hh,h]
    simp [pol,cross]

end SevenColumns
