import SpecChart
import SynthDilation
import ChannelLift
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace Spectral
variable {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    {I J : Type} [Fintype I] [Fintype J] {A : Matrix N N ℂ} {B : Matrix M N ℂ}

open SplitSquares (Chart)

omit [DecidableEq M] in
/-- No chart data are hypotheses of this result. B can be rectangular,
rank deficient, and expansive on other singular subspaces. -/
theorem completion (h : InRing p B) :
    ∃ (J : Type) (_ : Fintype J) (V : Matrix (M ⊕ (J×N)) N ℂ),
      InRing p V ∧ Vᴴ*V=1 ∧
      ∀ v : N → ℂ,(Bᴴ*B) *ᵥ v=v → V *ᵥ v=Sum.elim (B *ᵥ v) 0 := by
  let A := Bᴴ*B
  have r : InRing p A := h.adj.mul h
  have a : A.IsHermitian := by unfold A;exact isHermitian_conjTranspose_mul_self _
  obtain ⟨I,i,⟨b⟩⟩ := basis_exists r
  letI : Finite (Upper p a) := finite_upper b
  letI := Fintype.ofFinite (Upper p a)
  obtain ⟨E⟩ := chart (a:=a) r b
  let D₀ := gen p A-1
  let d := identify r a D₀
  have im : act r a d=Bᴴ*B-1 := act_identify _ _ _
  have sym : dagger a D₀=D₀ := Subtype.ext (by
    change (A-1)ᴴ=A-1
    rw [conjTranspose_sub,a.eq,conjTranspose_one])
  have real : star d.val=d.val := (project_star a D₀).symm.trans (congrArg _ sym)
  obtain ⟨l,J,j,Q,v,k⟩ := SplitSquares.extension E (locality p) B (act r a) (act_star r E)
    d real im
  refine ⟨J,j,_,?_,v,k⟩
  exact Catalytic.correction_inside (ringP p) _ _ _ _ h (r.sub identity_ring)
    (act_mem r a _) (act_mem r a _) (fun i y => act_mem r a (Q i.1) i.2 y)

end Spectral

end
end Synthesis
#print axioms Synthesis.Spectral.completion
