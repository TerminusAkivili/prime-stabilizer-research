/- Compare the integer decoder to complex Fourier sums with explicit rays. -/
import StrangePhase

namespace StrangeComplex
open StrangePlan StrangePhase Complex
open scoped ComplexConjugate
noncomputable section

abbrev Vec := ℕ → ℂ
def vec (v : Ket) : Vec := fun x => embed (v x)

def Ray (g : Goal) (v : Vec) : Prop :=
  let a := v 0
  let b := v 1
  let c := v 2
  let ref := a = b ∧ c = -a
  let pos := a = c ∧ b = a*ξ
  let neg := a = c ∧ b = a*conj ξ
  a ≠ 0 ∧ match g with
    | .reflection => ref
    | .xi => pos
    | .conjugate => neg
    | .either => pos ∨ neg
    | .flat => ref ∨ pos ∨ neg

theorem embed_zero : embed (0,0) = 0 := by simp [embed]

theorem phase_pos (a b : E) (h : times a (-3,-8) = times b (7,0)) :
    embed b = embed a * ξ := by
  have r := congrArg embed h
  rw [embed_mul,embed_mul] at r
  rw [show embed (-3,-8) = -3-8*ω by norm_num [embed]; ring,
      show embed (7,0) = 7 by norm_num [embed]] at r
  rw [ξ]
  linear_combination -r/7

theorem phase_neg (a b : E) (h : times a (5,8) = times b (7,0)) :
    embed b = embed a * conj ξ := by
  have r := congrArg embed h
  rw [embed_mul,embed_mul] at r
  rw [show embed (5,8) = 5+8*ω by norm_num [embed],
      show embed (7,0) = 7 by norm_num [embed]] at r
  rw [barXi]
  linear_combination -r/7

theorem ray_of_test (g : Goal) (v : Ket) (h : isTarget g v = true) : Ray g (vec v) := by
  have ref : v 0 = v 1 ∧ v 2 = (-(v 0).1,-(v 0).2) →
      vec v 0 = vec v 1 ∧ vec v 2 = -vec v 0 := by
    rintro ⟨a,b⟩
    refine ⟨congrArg embed a,?_⟩
    simp only [vec,b,embed,Int.cast_neg]
    ring
  have pos : v 0 = v 2 ∧ times (v 0) (-3,-8) = times (v 1) (7,0) →
      vec v 0 = vec v 2 ∧ vec v 1 = vec v 0 * ξ :=
    fun k => ⟨congrArg embed k.1,phase_pos _ _ k.2⟩
  have neg : v 0 = v 2 ∧ times (v 0) (5,8) = times (v 1) (7,0) →
      vec v 0 = vec v 2 ∧ vec v 1 = vec v 0 * conj ξ :=
    fun k => ⟨congrArg embed k.1,phase_neg _ _ k.2⟩
  simp only [isTarget,Bool.and_eq_true,bne_iff_ne] at h
  refine ⟨fun e => h.1 (embed_inj (e.trans embed_zero.symm)),?_⟩
  have p := h.2
  cases g <;> simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at p
  · exact ref p
  · exact pos p
  · exact neg p
  · exact Or.imp pos neg p
  · rcases p with (k|k)|k
    · exact Or.inl (ref k)
    · exact Or.inr (Or.inl (pos k))
    · exact Or.inr (Or.inr (neg k))

def sum3 (f : Vec) := f 0 + (f 1 + f 2)

def correctC (c : Corr) (v : Vec) : Vec := fun i =>
  let y := (i+c.j)%3
  let w := if c.f == 0 then v y else
    sum3 fun t => ω^(t*y+(c.f-1)*t*t) * v t
  ω^(c.l*y+c.k*y*y) * w

/-- Normalization is carried as a separate positive squared denominator.
For a pure clock the two Fourier sums reduce to extraction of one component. -/
def branchC (n : ℕ) (d : Axis) (s : ℕ) (v : Vec) : Vec := fun y =>
  let p := 3^d.index
  let u := y%p + 3*(y-y%p)
  let r := if d.dual then d.r-p else d.r
  let k := s + dot n u r
  if d.q == 0 then v (u + p*((2*k)%3))
  else
    let e := dot n d.q r
    sum3 fun t =>
      let z := tritAdd n u t d.q
      let a := if d.dual then sum3 fun h => ω^(2*h*t) * v (z+h*p) else v z
      ω^(2*k*t+e*t*t) * a

theorem correct_commutes (c : Corr) (v : Ket) :
    vec (applyCorr c v) = correctC c (vec v) := by
  funext i
  by_cases h : c.f == 0 <;>
    simp [vec,applyCorr,correctC,h,triple,embed_add,embed_phase,sum3]

theorem branch_commutes (n : ℕ) (d : Axis) (s : ℕ) (v : Ket) :
    vec (branch n d s v) = branchC n d s (vec v) := by
  funext y
  by_cases q : d.q == 0
  · simp [vec,branch,branchC,q]
  · by_cases h : d.dual <;>
      simp [vec,branch,branchC,q,h,triple,embed_add,embed_phase,sum3]

def energy (v : Vec) := normSq (v 0) + normSq (v 1) + normSq (v 2)
def intEnergy (v : Ket) :=
  (StrangePlan.sq (v 0) + StrangePlan.sq (v 1) + StrangePlan.sq (v 2)).toNat

theorem energy_exact (v : Ket) : (intEnergy v : ℝ) = energy (vec v) := by
  have h := add_nonneg (add_nonneg (sq_nn (v 0)) (sq_nn (v 1))) (sq_nn (v 2))
  rw [intEnergy, ← Int.cast_natCast, Int.toNat_of_nonneg h]
  simp only [energy,vec,Int.cast_add,embed_sq]

#print axioms ray_of_test
#print axioms branch_commutes
end
end StrangeComplex
