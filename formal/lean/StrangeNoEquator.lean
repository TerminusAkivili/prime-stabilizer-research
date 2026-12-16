/- Interpret the small-input calculation as a statement about complex rays
in the clock basis and three quadratic Fourier bases. -/
import StrangeThree
import StrangeBorn

namespace StrangeNoEquator
open StrangePlan StrangePhase StrangeSmall StrangeComplex StrangeBorn Complex
noncomputable section

def relative (a b : ℂ) : Prop := b = a ∨ b = ω*a ∨ b = ω^2*a

def flatMagic (v : Vec) : Prop :=
  v 0 ≠ 0 ∧ normSq (v 0) = normSq (v 1) ∧ normSq (v 0) = normSq (v 2) ∧
  ¬ (relative (v 0) (v 1) ∧ relative (v 0) (v 2))

def equatorial (v : Vec) : Prop :=
  ∃ f : ℕ, f < 4 ∧ flatMagic (correctC ⟨f,0,0,0⟩ v)

theorem cube_test (a b : E) :
    isCubeMultiple a b = true ↔ relative (embed a) (embed b) := by
  simp only [isCubeMultiple, Bool.or_eq_true, beq_iff_eq, relative]
  rw [← show embed (phase 1 a) = ω * embed a by rw [embed_phase,pow_one],
      ← embed_phase, embed_inj.eq_iff,embed_inj.eq_iff,embed_inj.eq_iff]
  exact ⟨fun h => by rcases h with (h|h)|h
                     · exact .inl h.symm
                     · exact .inr (.inl h.symm)
                     · exact .inr (.inr h.symm),
         fun h => by rcases h with h|h|h
                     · exact .inl (.inl h.symm)
                     · exact .inl (.inr h.symm)
                     · exact .inr h.symm⟩

theorem flat_test (v : Ket) : equator v = true ↔ flatMagic (vec v) := by
  have e (x : E) : x ≠ (0,0) ↔ embed x ≠ 0 := by
    rw [← embed_zero,embed_inj.ne_iff]
  have a (x y : E) : StrangePlan.sq x = StrangePlan.sq y ↔
      normSq (embed x) = normSq (embed y) := by
    rw [← embed_sq,← embed_sq, Int.cast_inj]
  simp only [equator,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,Bool.not_eq_true',
    ← Bool.not_eq_true, cube_test,flatMagic,vec,e,a,and_assoc]

theorem tests_exact (v : Ket) : tests v = true ↔ equatorial (vec v) := by
  simp only [tests,List.any_eq_true,List.mem_range,flat_test,correct_commutes,equatorial]

theorem initial (n : ℕ) : vec (input n) = product n := by
  funext x
  simp [vec,input,embed,product]

theorem one_input : ¬ equatorial (product 1) := by
  rw [← initial,← tests_exact,one]
  decide

theorem two_inputs (d : Axis) (s : ℕ) (hd : d.valid 2) (hs : s < 3) :
    ¬ equatorial (branchC 2 d s (product 2)) := by
  rw [← initial,← branch_commutes,← tests_exact,two d s hd hs]
  decide

theorem three_inputs (d : Axis) (s : ℕ) (e : Axis) (t : ℕ)
    (hd : d.valid 3) (hs : s < 3) (he : e.valid 2) (ht : t < 3) :
    ¬ equatorial (branchC 2 e t (branchC 3 d s (product 3))) := by
  rw [← initial,← branch_commutes,← branch_commutes,← tests_exact,
    StrangeThree.noTriple d s e t hd hs he ht]
  decide

#print axioms one_input
#print axioms two_inputs
#print axioms three_inputs
end
end StrangeNoEquator
