import HepPolynomial

namespace Heptad
open Finset RankTransfer ComplexConjugate AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open SevenBits (bit wt pm)
open SevenFlags (Labels phase)
open scoped Classical BigOperators
noncomputable section
variable {n i j a b c d r u v w : ℕ}
variable {x y : ℂ} {ψ : Inp} {f g : Reg → ℂ} {s t : Code Reg}
   {A : Op Reg Out} {l m : Labels}

/-- A correction is fixed on the record, before quantifying over unknown
pure inputs. Coarse successful records may have an unobserved environment. -/
def Herald (A : Op Reg Out) :=
  ∃ T : Clifford Out Out,∀ ψ : Inp,mass ψ=1 → ¬Ray ψ →
    Hidden (T.map (A (copies 7 ψ))) ccz

def Useful (A : Op Reg Out) := Herald A ∧ ∃ x y,A (input x y)≠0

def identical : Set (Reg → ℂ) := Set.range (copies 7 : Inp → _)

theorem erases : Erases identical Herald Useful := by
  intro A h
  by_cases e : ∃ x y,A (input x y)≠0
  · exact .inr ⟨h,e⟩
  push Not at e
  left
  rintro _ ⟨ψ,rfl⟩
  rw [← input_of ψ,e]

theorem Herald.direct (h : Herald A) :
    ∃ T : Clifford Out Out,SevenUniversal.universal (coeffs (T.map.toLinearMap.comp A)) := by
  obtain ⟨T,e⟩ := h
  refine ⟨T,?_⟩
  intro z t w _
  let ψ := single 1 z
  have n : ψ≠0 := fun q => one_ne_zero (congrFun q 0 : (1:ℂ)=0)
  have m : ¬Ray (Weyl.normalize ψ) := by
    intro r
    have b := r.scale (Weyl.amp_ne n)
    rw [Weyl.restore] at b
    exact ((magic n).mp t) b
  obtain ⟨c,g⟩ := (e _ (Weyl.unit n) m).scale ccz_ne
  have j : T.map (A (input 1 z))=(Weyl.amplitude ψ^7*c) • ccz := by
    change T.map (A (copies 7 ψ))=_
    have k : copies 7 ψ=Weyl.amplitude ψ^7 • copies 7 (Weyl.normalize ψ) := by
      rw [← input_of ψ,← input_of (Weyl.normalize ψ),← input_scale]
      exact congrArg₂ input (congrFun (Weyl.restore ψ).symm 0) (congrFun (Weyl.restore ψ).symm 1)
    rw [k,map_smul,map_smul,g,smul_smul]
  rw [at_word,at_word,LinearMap.comp_apply,LinearEquiv.coe_coe,j]
  simp only [Pi.smul_apply,smul_eq_mul,ccz_at,show SevenBits.cczSign 0=1 by decide,
    Int.cast_one,one_mul,mul_comm]

theorem Herald.line (h : Herald A) :
    ∃ T : Clifford Out Out,∀ x y,∃ c : ℂ,T.map (A (input x y))=c • ccz := by
  obtain ⟨T,q⟩ := h.direct
  exact ⟨T,universal_line q⟩

theorem from_line (T : Clifford Out Out)
    (h : ∀ x y,∃ c : ℂ,T.map (A (input x y))=c • ccz) : Herald A := by
  refine ⟨T,fun ψ _ _ => ?_⟩
  rw [← input_of ψ]
  obtain ⟨c,e⟩ := h _ _
  rw [e];exact Hidden.of_scale _ _

theorem unlocked : Unlocked Useful := by
  rintro A _ ⟨h,x,y,n⟩ v k
  obtain ⟨T,z⟩ := h.line
  obtain ⟨c,e⟩ := z x y
  have u : c≠0 := fun a => T.ne n (by rw [e,a,zero_smul])
  have t := T.eigen (locks_le _ (input x y) k)
  rw [e] at t
  obtain ⟨d,b,l⟩ := t
  rw [shift_scale,smul_comm d] at l
  exact (map_eq_zero_iff _ T.lab.injective).mp (ccz_clear
    ⟨d,b,(smul_right_injective _ u) l⟩)

theorem Useful.size (h : Useful A) (r : Live A) : Fintype.card (checks A)=16 := by
  have e := r.clear (unlocked A r h)
  change _ * Fintype.card (Space 3)=Fintype.card (Space 7) at e
  rw [card,card] at e;omega

end

end Heptad
#print axioms Heptad.erases
#print axioms Heptad.Herald.line
#print axioms Heptad.unlocked
#print axioms Heptad.Useful.size
