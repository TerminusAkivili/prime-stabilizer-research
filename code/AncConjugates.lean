import SynthKron
import SynthBench
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
    [AddCommGroup Z] [Fintype Z] {f g : X → ℂ} {A : Op X Y} {B : Op Y Z}
    {u : Label X}
open Postselect (Triple cubic)
open RegisterPath (normal normal_sq normal_ne)
open Planar (cubicUnit unit_cubic)
variable {s : Bench p} {I J : Type} [Fintype I] [Fintype J]
    {F : s.Θ → I → Op X Y} {G : s.Θ → J → Op Y Z}
namespace Ancilla
local notation "𝔽" => ZMod p
local notation "χ" => ZMod.stdAddChar

theorem reading (h : p≠2) {t : 𝔽} (a : t≠0) :
    ∃ σ : K p →+* ℂ,σ ⟨root p,root_K p⟩=χ t := by
  have r : IsPrimitiveRoot (root p) p := by simpa [period,h] using primitive p
  have q : IsPrimitiveRoot (χ t) p := by
    rw [IsPrimitiveRoot.iff_def]
    simp only [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,
      ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N:=p)),ZMod.injective_stdAddChar.eq_iff,
      mul_eq_zero,a,or_false,ZMod.natCast_eq_zero_iff]
    simp
  have v := (Fact.out:p.Prime).pos
  have g : IsIntegral ℚ (root p) := (root_int p).tower_top
  have e : χ t ∈ (minpoly ℚ (root p)).aroots ℂ := by
    refine Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero g,?_⟩
    rw [← Polynomial.cyclotomic_eq_minpoly_rat r v,
      Polynomial.cyclotomic_eq_minpoly_rat q v,minpoly.aeval]
  let x := (⟨χ t,e⟩ : {x // x ∈ (minpoly ℚ (root p)).aroots ℂ})
  exact ⟨((IntermediateField.algHomAdjoinIntegralEquiv ℚ g).symm x).toRingHom,
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ g x⟩

theorem readings (h : p≠2) :
    ∃ σ : 𝔽 → (K p →+* ℂ),σ 1=(K p).subtype ∧ ∀ t : 𝔽,t≠0 →
      σ t ⟨root p,root_K p⟩=χ t := by
  have g (t : 𝔽) : ∃ σ : K p →+* ℂ,(t=1 → σ=(K p).subtype) ∧
      (t≠0 → σ ⟨root p,root_K p⟩=χ t) := by
    by_cases u : t=1
    · subst t
      exact ⟨_,fun _ => rfl,fun _ => by change root p=_;simp [root,h]⟩
    by_cases v : t=0
    · exact ⟨(K p).subtype,fun e => (u e).elim,fun m => (m v).elim⟩
    obtain ⟨σ,m⟩ := reading h v
    exact ⟨σ,fun e => (u e).elim,fun _ => m⟩
  choose σ b c using g
  exact ⟨σ,b 1 rfl,c⟩

end Ancilla

end
end Synthesis
#print axioms Synthesis.Ancilla.reading
#print axioms Synthesis.Ancilla.readings
