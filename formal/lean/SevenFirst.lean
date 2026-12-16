/- Prescribed first words in the signed chart model. No pruned
decision diagram or imported table of first-word optima is used. -/
import SevenAchieve
namespace SevenFirst
open SevenGame SevenBits SevenFlags SevenFlagData SevenFlagAudit SevenAchieve

abbrev Counts := ℕ × ℕ × ℕ
def types : List Counts :=
  (List.range 8).flatMap fun x => (List.range (8-x)).flatMap fun y =>
    ((List.range (8-x-y)).filter fun z => x+y+z != 0).map fun z => (x,y,z)
def letters (a : ℕ) : Counts :=
  let y := wt (shift a &&& clock a)
  (wt (shift a)-y,y,wt (clock a)-y)
def admits (t : Counts) (g : Labels) := g.any fun a => letters a == t
def available (t : Counts) := groups.any (admits t)
def signed (t : Counts) (s : ℕ) := 1+(1+s+2*(t.1+8*t.2.1+64*t.2.2))^7
def top (t : Counts) :=
  [(7,0,0),(0,7,0),(0,0,7),(1,2,2),(2,1,2),(2,2,1),(2,2,2)].contains t

def target (t : Counts) : ℤ := if top t then 48 else if available t then 32 else 0

structure ProofData where
  pos : Plan
  neg : Plan
  i : ℕ
  leaves : List Plan

def fixedTest (t : Counts) (c : ProofData) :=
  let g := listAt c.i
  if available t then c.i < groups.length && admits t g &&
    verifyAll c.leaves (fixedKeys g) &&
    decide (sumM ((fixedKeys g).map bound) = .scalar 32)
  else true

def checkAll (t : Counts) (c : ProofData) :=
  verify c.pos (signed t 0) && verify c.neg (signed t 1) &&
  decide ((bound (signed t 0)).plus (bound (signed t 1)) = M.scalar (target t)) &&
  fixedTest t c

def adaptive (t : Counts) (x y : ℂ) : Set ℝ :=
  {z | ∃ a b, R x y (signed t 0) a ∧ R x y (signed t 1) b ∧
                       z = factor x y*(a+b)/16}
def prechosen (t : Counts) (x y : ℂ) : Set ℝ :=
  {z | z = 0 ∨ ∃ g ∈ groups, admits t g = true ∧
      ∃ a, SevenFlags.Fixed groups x y (fixedKeys g) a ∧ z = factor x y*a/16}

theorem both {t : Counts} {c : ProofData} (p : checkAll t c = true)
    (x y : ℂ) (h : Complex.normSq x + Complex.normSq y = 1) :
    IsGreatest (adaptive t x y) (target t * m3 x y / 96) ∧
    IsGreatest (prechosen t x y) (if available t then m3 x y/3 else 0) := by
  simp only [checkAll,Bool.and_eq_true,decide_eq_true_eq] at p
  obtain ⟨⟨⟨l,r⟩,e⟩,f⟩ := p
  have nn : 0 ≤ factor x y := Complex.normSq_nonneg _
  have nn' : 0 ≤ m3 x y := by rw [invariant _ _ h]; exact mul_nonneg (by norm_num) nn
  have add : (bound (signed t 0)).q x y + (bound (signed t 1)).q x y = (target t:ℝ) := by
    rw [← plus_q,e,scalar_q x y h]
  constructor
  · constructor
    · refine ⟨_,_,attains l x y,attains r x y,?_⟩
      rw [add,invariant _ _ h]
      ring
    · rintro z ⟨a,b,ha,hb,rfl⟩
      have k := add_le_add (certificate all_valid ha) (certificate all_valid hb)
      unfold bound at add
      rw [add] at k
      rw [invariant _ _ h]
      linarith [mul_le_mul_of_nonneg_left k nn]
  · by_cases ht : available t = true
    · rw [if_pos ht]
      simp only [fixedTest,ht,if_true,Bool.and_eq_true,decide_eq_true_eq] at f
      obtain ⟨⟨⟨hi,ad⟩,v⟩,d⟩ := f
      constructor
      · right
        refine ⟨_,at_mem _ hi,ad,_,joint v x y,?_⟩
        rw [d,scalar_q _ _ h,invariant _ _ h]
        norm_num
        ring
      · rintro z (rfl|⟨g,hg,_,a,ha,rfl⟩)
        · exact div_nonneg nn' (by norm_num)
        · exact (upper x y h).2 g hg a ha
    · rw [if_neg ht]
      refine ⟨Or.inl rfl,?_⟩
      rintro z (rfl|⟨g,hg,ad,_⟩)
      · exact le_rfl
      · exact False.elim (ht (List.any_eq_true.mpr ⟨g,hg,ad⟩))

set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem counts : types.length = 119 ∧
    (types.filter (fun t => target t == 48 && available t)).length = 7 ∧
    (types.filter (fun t => target t == 32 && available t)).length = 72 ∧
    (types.filter (fun t => target t == 0 && !available t)).length = 40 := by
  decide +kernel

#print axioms counts
#print axioms both
end SevenFirst
