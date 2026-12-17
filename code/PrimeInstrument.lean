import PrimeSend
import AbelWinning
import AbelStream
open Finset RankTransfer RegisterPath Postselect AbelPauli
open scoped Classical
namespace PrimeCircuit
noncomputable section
variable {p n m : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module (ZMod p) X] [Module (ZMod p) Y] [Module (ZMod p) Z]

variable {B : Op X Y} {ok : Op X Y → Prop}

omit [Module (ZMod p) X] [Module (ZMod p) Y] [Fact p.Prime] in
theorem accept_one (h : AbelPauli.Branch p B ∨ B=0) (A : Op X X)
    (e : ok (B.comp A)) :
    Run p ok A (fun f => mass (B (A f))) := by
  rcases h with ⟨J,_,G,t,j,rfl⟩|rfl
  · have g := Run.choose (ok:=ok) t A (fun _ : Unit => j) (fun _ _ _ => rfl)
      (fun _ f => mass ((G j) (A f))) (fun _ => .accept _ e)
    simpa using g
  · have z : (fun f => mass ((0 : Op X Y) (A f))) = 0 := by
      funext f
      exact (Fidelity.mass_zero _).mpr rfl
    rw [z]
    exact .quit _

/-- The same apparatus for every unknown input. An independent coin
precedes a stabilizer Bell measurement selected by the coin. There is
no requirement on the size or the probability of a single record. -/
theorem extraction_circuit (odd : p≠2) :
    ∃ q : (Inputs p X → ℂ) → ℝ,
    Adaptive p (Success p) q ∧
    (∀ f : X → ℂ, mass f=1 → ¬PauliLine.Ray p f →
      0 < q (copies (count p) f) ∧ q (copies (count p) f) ≤ 1) ∧
    (∀ S : Set (X → ℂ), IsCompact S → (∀ f ∈ S, mass f=1 ∧ ¬PauliLine.Ray p f) →
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ f ∈ S, r ≤ q (copies (count p) f)) := by
  letI := has_plan p X
  choose D c hc hb hs using (transfer (X:=X) odd)
  let z := normal (Plan p X)
  let q (f : Inputs p X → ℂ) := ∑ s, mass (D s (z • f))
  let A := (LinearMap.id : Op (Inputs p X) (Inputs p X))
  have hh : Adaptive p (Success p) q := by
    have m : mass (fun _ : Plan p X => z)=1 := by
      simpa [mass,mul_comm,z] using normal_sq (Plan p X)
    have w : Schedule p (fun _ : Plan p X => z • A) := .coin _ m
    refine Run.step A (v:=fun s f => mass (D s (z • f))) w ?_
    intro s
    change Run p (Success p) (z • A) _
    exact accept_one (hb s) _ (correct odd (hs s) z)
  have upper (f : X → ℂ) (hf : mass f=1) : q (copies (count p) f) ≤ 1 := by
    have h := Run.bound hh (copies (count p) f)
    simpa only [LinearMap.id_apply,mass_copies,hf,one_pow] using h
  let w (s : Plan p X) := ‖z‖^2 * ‖c s‖^2
  have hw (s : Plan p X) : 0 < w s :=
    mul_pos (pow_pos (norm_pos_iff.mpr (normal_ne _)) _) (pow_pos (norm_pos_iff.mpr (hc s)) _)
  have eq (f : X → ℂ) : q (copies (count p) f) = yieldOn w f := by
    simp only [q,yieldOn,map_smul,hs,Fidelity.mass_scale,w,mul_assoc]
  have lower (S : Set (X → ℂ)) (a : IsCompact S)
      (h : ∀ f ∈ S,mass f=1 ∧ ¬PauliLine.Ray p f) :
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ f ∈ S,r ≤ q (copies (count p) f) := by
    simp only [eq]
    exact Postselect.uniform odd w hw S a (fun f hf => ⟨nz (h f hf).1,(h f hf).2⟩)
  refine ⟨q,hh,?_,lower⟩
  intro f hf nr
  obtain ⟨r,hr,_,k⟩ := lower {f} isCompact_singleton (by simpa using And.intro hf nr)
  exact ⟨hr.trans_le (k f (Set.mem_singleton _)),upper f hf⟩

end
end PrimeCircuit
#print axioms PrimeCircuit.extraction_circuit
