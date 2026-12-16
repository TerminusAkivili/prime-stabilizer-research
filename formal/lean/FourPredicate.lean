/- Standalone complex criterion for independent four-input replay.
The identical predicate is used in StrangeNoEquator for shorter inputs. -/
import StrangeSmall
import StrangeBorn

namespace FourPredicate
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

#print axioms tests_exact
end
end FourPredicate
