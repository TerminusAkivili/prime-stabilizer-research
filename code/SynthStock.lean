import SynthFilter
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

open Postselect (Triple)
abbrev Word (p : ℕ) := Option (Fin (period p))

def fromCode {I J : Type} [Fintype I] (a : I × J → Word p) : Op I J :=
  kernel (fun t => (a t).elim 0 (fun i => root p^i.val))

theorem codes (e : Elementary p X) (d : Elementary p Y) (h : Live A) :
    ∃ a : X × Y → Word p,∃ c : ℂ,c≠0 ∧ A=c • fromCode a := by
  obtain ⟨a,c,v,b⟩ := coded (both e d) h.ray
  refine ⟨a,c,v,?_⟩
  rw [← matrix_op A,funext b]
  ext f y;simp [fromCode,kernel,mul_assoc,mul_sum]

theorem field_site (p : ℕ) [Fact p.Prime] : Elementary p (ZMod p) := p_torsion p
theorem triple (p : ℕ) [Fact p.Prime] : Elementary p (Triple p) :=
  both (field_site p) (both (field_site p) (field_site p))

omit [AddCommGroup X] [Fintype X] in
theorem Draws.scale {A : Op (Fin n → X) (Triple p)} (h : Draws p n A) (c : ℂ) :
    Draws p n (c • A) := by
  intro v
  obtain ⟨a,b⟩ := h v
  exact ⟨c*a,by rw [LinearMap.smul_apply,b,smul_smul]⟩

def Pick (p : ℕ) [Fact p.Prime] (X : Type) [AddCommGroup X] [Fintype X] (n : ℕ) :=
  {a : (Fin n → X) × Triple p → Word p // Live (fromCode a) ∧ Draws p n (fromCode a)}

instance picks (p : ℕ) [Fact p.Prime] (X : Type) [AddCommGroup X] [Fintype X] (n : ℕ) :
    Fintype (Pick p X n) := by unfold Pick;infer_instance

set_option maxHeartbeats 900000 in
theorem choice_of_filter (e : Elementary p X) (h : mass f=1) (g : ¬Ray f) :
    ∃ a : Pick p X (unitsNeeded p),fromCode a.val (copies (unitsNeeded p) f)≠0 := by
  obtain ⟨A,d,k,u⟩ := distill e h g
  have l : Live A := ⟨d,fun z => u (by rw [z];rfl)⟩
  obtain ⟨a,c,v,rfl⟩ := codes (multi e (Fin (unitsNeeded p))) (triple p) l
  have w : fromCode a (copies (unitsNeeded p) f)≠0 :=
    fun t => u (by rw [LinearMap.smul_apply,t,smul_zero])
  have r := d.scale c⁻¹
  have q := k.scale c⁻¹
  rw [inv_smul_smul₀ v] at r q
  exact ⟨⟨a,⟨r,fun b => w (by rw [b];rfl)⟩,q⟩,w⟩

/-- One fixed finite, fully heralded menu. The input does not select the
index. Every index is tried with positive probability on fresh copies. -/
def Stock (p : ℕ) [Fact p.Prime] {Θ X : Type} [AddCommGroup X] [Fintype X]
    (s : Θ → X → ℂ) :=
  ∃ (n : ℕ) (I : Type) (_ : Fintype I) (A : I → Op (Fin n → X) (Triple p)),
    (∀ i,AbelPauli.Branch p (A i)) ∧
    (∀ i θ,∃ c : ℂ,A i (copies n (s θ))=c • Planar.cubicUnit p) ∧
    ∀ θ,∃ i,A i (copies n (s θ))≠0

set_option maxHeartbeats 800000 in
theorem supply {Θ : Type} (s : Θ → X → ℂ) (e : Elementary p X)
    (h : ∀ θ,mass (s θ)=1) (g : ∀ θ,¬Ray (s θ)) : Stock p s := by
  let n := unitsNeeded p
  let I := Pick p X n
  choose c d t using fun i : I => i.property.1.postselect (multi e (Fin n)) (triple p)
  refine ⟨n,I,inferInstance,fun i => c i • fromCode i.val,t,fun i θ => i.property.2.scale (c i) (s θ),fun θ => ?_⟩
  obtain ⟨a,w⟩ := choice_of_filter e (h θ) (g θ)
  exact ⟨a,smul_ne_zero (d a) w⟩

end
end Synthesis
#print axioms Synthesis.codes
#print axioms Synthesis.choice_of_filter
#print axioms Synthesis.supply
