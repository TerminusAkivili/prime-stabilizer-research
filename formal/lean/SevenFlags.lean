/- Direct flag certificate on signed terminal groups. No external edge
file or maximizing choice is supplied. Keys deliberately forget information.
A collision is safe because every inequality is tested again on the same
map from keys to Hermitian forms. -/
import SevenGame
import SevenBits
namespace SevenFlags
open SevenGame SevenBits

abbrev Labels := List ℕ
def shift (g : ℕ) := g % 128
def clock (g : ℕ) := g / 128 % 128
def phase (g : ℕ) := wt (shift g &&& clock g) + 2*(g/16384)
def neg (g : ℕ) := g ^^^ 16384

/-- Multiplication of signed Pauli words, including the factor from Z X. -/
def product (a b c : ℕ) : Bool :=
  (a ^^^ b)%16384 == c%16384 &&
  (phase a + phase b + 2*wt (clock a &&& shift b))%4 == phase c%4

def chart (g : Labels) : Bool :=
  g.length == 16 && g[0]? == some 0 &&
    (g.map (·%16384)).eraseDups.length == 16 &&
    g.all (· < 32768) &&
    (List.range 16).all fun i => (List.range 16).all fun j =>
      product g[i]! g[j]! g[i ^^^ j]!

/-- The Gram contribution of a single word on one weight-one or weight-two
basis input. Off-diagonal entries use input weight two, output weight one. -/
def term (g u j : ℕ) : M :=
  let k := wt (u ^^^ shift g)
  let q := (phase g + 2*wt (u &&& clock g))%4
  let r : ℤ := if q == 0 then 1 else if q == 2 then -1 else 0
  let i : ℤ := if q == 1 then 1 else if q == 3 then -1 else 0
  if j == 1 then
    if k == 1 then ⟨r,0,0,0⟩ else M.scalar 0
  else if k == 2 then ⟨0,r,0,0⟩ else if k == 1 then ⟨0,0,r,i⟩ else M.scalar 0

def weight (j : ℕ) := (List.range 128).filter fun u => wt u == j
def sumM (l : List M) : M := l.foldr M.plus (.scalar 0)
def gram (g : Labels) : M :=
  sumM (g.map fun a =>
    (sumM ((weight 1).map fun u => term a u 1)).plus
    (sumM ((weight 2).map fun u => term a u 2)))

/-- A permutation-invariant key, deliberately used only to share a bound. -/
def atom (g : ℕ) :=
  let x := shift g
  let z := clock g
  let y := wt (x &&& z)
  (1+g/16384+2*((wt x-y)+8*y+64*(wt z-y)))^7

abbrev Tokens := List (ℕ × ℕ)
def tokens (g : Labels) : Tokens := g.map fun x => (atom x,atom (neg x))

/-- A mask for the surviving subspace and a mask for the changed signs. -/
def key : Tokens → ℕ → ℕ → ℕ
  | [],_,_ => 0
  | (a,b)::l,v,d =>
      (if v%2 == 0 then 0 else if d%2 == 0 then a else b) + key l (v/2) (d/2)

def full : ℕ := 65535
def zero : ℕ := 1
def mask (r : ℕ) : ℕ :=
  ((List.range 16).map fun i => if wt (r &&& i)%2 == 0 then 2^i else 0).sum
def kernels : List ℕ := (List.range 16).map mask
def parents (v : ℕ) : List ℕ :=
  ((kernels.map (· &&& v)).filter (· != v)).eraseDups
def descend (l : List ℕ) := (l.flatMap parents).eraseDups
def rank3 := parents full
def rank2 := descend rank3
def rank1 := descend rank2
def levels := [full] ++ rank3 ++ rank2 ++ rank1

/- All linear character restrictions. The duplicate restrictions of
different ambient characters on a smaller subspace are identified. -/
set_option maxHeartbeats 0 in
theorem incidence :
    kernels.eraseDups.length = 16 ∧ rank3.length = 15 ∧ rank2.length = 35 ∧
    rank1.length = 15 ∧ descend rank1 = [zero] ∧
    (levels.flatMap fun v => (parents v).map (v,·)).length = 240 ∧
    rank3.all (fun v => (parents v).length == 7) = true ∧
    rank2.all (fun v => (parents v).length == 3) = true ∧
    rank1.all (fun v => (parents v).length == 1) = true := by
  decide +kernel

inductive Table where
  | empty
  | branch (l : Table) (k : ℕ) (m : M) (r : Table)

/-- No sortedness assumption. Any assignment giving valid inequalities works. -/
def find : Table → ℕ → M
  | .empty,_ => .scalar 0
  | .branch l k m r, j => if j < k then find l j else if k < j then find r j else m

def potential (t : Table) (j : ℕ) : M :=
  let m := find t j
  if m.positive then m else .scalar 0

def adaptiveCheck (t : Table) (l : Tokens) : Bool :=
  levels.all fun v => (parents v).all fun u =>
    ((potential t (key l v 0)).plus (potential t (key l v (v ^^^ u)))).below
      (potential t (key l u 0))

def fixedForm (t : Table) (l : Tokens) : M :=
  sumM (kernels.map fun a => potential t (key l full (full ^^^ a)))

def checkRow (t : Table) (g : Labels) : Bool :=
  let l := tokens g
  chart g && decide (gram g = potential t (key l full 0)) &&
  (fixedForm t l).below (.scalar 32) && adaptiveCheck t l

/-- A branch with a potentially positive outcome admits a terminal chart.
The chart may change between nodes. Failure and mixing are always allowed. -/
inductive Run (gs : List Labels) (x y : ℂ) : ℕ → ℝ → Prop where
  | abandon (k : ℕ) : Run gs x y k 0
  | win {g : Labels} : g ∈ gs → Run gs x y (key (tokens g) full 0) ((gram g).q x y)
  | fork {g : Labels} {u v : ℕ} {p q : ℝ} :
      g ∈ gs → v ∈ levels → u ∈ parents v →
      Run gs x y (key (tokens g) v 0) p →
      Run gs x y (key (tokens g) v (v ^^^ u)) q →
      Run gs x y (key (tokens g) u 0) (p+q)
  | mix {k : ℕ} {p q a : ℝ} : 0 ≤ a → a ≤ 1 →
      Run gs x y k p → Run gs x y k q → Run gs x y k (a*p+(1-a)*q)

theorem certificate {gs : List Labels} {t : Table} (c : gs.all (checkRow t) = true)
    {x y : ℂ} {j : ℕ} {p : ℝ} (h : Run gs x y j p) :
    p ≤ (potential t j).q x y := by
  have row := List.all_eq_true.mp c
  induction h with
  | abandon j =>
    apply q_nonnegative
    simp only [potential]
    split
    · assumption
    · decide
  | @win g hg =>
    have f := row g hg
    simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at f
    exact le_of_eq (congrArg (fun m : M => m.q x y) f.1.1.2)
  | @fork g u v p q hg hv hu _ _ a b =>
    have f := row g hg
    simp only [checkRow,Bool.and_eq_true,adaptiveCheck,List.all_eq_true] at f
    have d := dominates (f.2 v hv u hu) x y
    rw [plus_q] at d
    exact le_trans (add_le_add a b) d
  | mix ha ha1 _ _ p q =>
    have u := add_le_add (mul_le_mul_of_nonneg_left p ha)
      (mul_le_mul_of_nonneg_left q (sub_nonneg.mpr ha1))
    linarith

/-- One fixed signed terminal basis, with aborts or mixing allowed within
each outcome for the purpose of this relaxation. -/
inductive Fixed (gs : List Labels) (x y : ℂ) : List ℕ → ℝ → Prop where
  | nil : Fixed gs x y [] 0
  | cons {k l p q} : Run gs x y k p → Fixed gs x y l q → Fixed gs x y (k::l) (p+q)

theorem fixed_sum {gs : List Labels} {t : Table} (c : gs.all (checkRow t) = true)
    {x y : ℂ} {l : List ℕ} {p : ℝ} (h : Fixed gs x y l p) :
    p ≤ (sumM (l.map (potential t))).q x y := by
  induction h with
  | nil => simp [sumM,M.q,M.scalar]
  | cons run _ ih =>
    simp only [List.map_cons,sumM,List.foldr_cons,plus_q]
    exact add_le_add (certificate c run) ih

def fixedKeys (g : Labels) :=
  kernels.map fun a => key (tokens g) full (full ^^^ a)

theorem two_bounds {gs : List Labels} {t : Table} (c : gs.all (checkRow t) = true)
    (h0 : potential t 1 = .scalar 48) (x y : ℂ)
    (h : Complex.normSq x + Complex.normSq y = 1) :
    (∀ p, Run gs x y 1 p → factor x y * p / 16 ≤ m3 x y / 2) ∧
    (∀ g ∈ gs, ∀ p, Fixed gs x y (fixedKeys g) p → factor x y * p / 16 ≤ m3 x y / 3) := by
  have nn : 0 ≤ factor x y := Complex.normSq_nonneg _
  constructor
  · intro p hp
    have k := certificate c hp
    rw [h0,scalar_q _ _ h] at k
    rw [invariant _ _ h]
    norm_num at k
    linarith [mul_le_mul_of_nonneg_left k nn]
  · intro g hg p hp
    have f := List.all_eq_true.mp c g hg
    simp only [checkRow,Bool.and_eq_true] at f
    have k := fixed_sum c hp
    simp only [fixedKeys,List.map_map,Function.comp_def] at k
    have r := le_trans k (dominates f.1.2 x y)
    rw [scalar_q _ _ h] at r
    rw [invariant _ _ h]
    norm_num at r
    linarith [mul_le_mul_of_nonneg_left r nn]

#print axioms incidence
#print axioms two_bounds
end SevenFlags
