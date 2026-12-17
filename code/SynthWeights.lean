import SynthEntries
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {I J M X Y Z : Type} [Fintype I] [Fintype J] [Fintype M]
    [Fintype X] [Fintype Y] [Fintype Z] {f g : X → ℂ} {A : Op X Y} {B : Op Y Z}
    {F : I → Op X Y} {G : J → Op Y Z}

/-- An auxiliary complete family for deterministic impossibility proofs.
Branches can be multiplied by arbitrary factors, including zero. A finite
random choice can thus be fixed while preserving completeness. -/
def Weighted (R : Subring ℂ) {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]
    (F : I → Op X Y) :=
  ∃ c : I → ℂ,Balanced (V:=fun _ => Y) (fun i => c i • F i) ∧
    ∀ i,Dens R (matrix (c i • F i))

theorem Weighted.of_all (b : Balanced (V:=fun _ => Y) F) (d : ∀ i,Dens R (matrix (F i))) :
    Weighted R F := ⟨fun _ => 1,by simpa,by simpa⟩

theorem Weighted.side (h : Weighted R F) :
    Weighted R (fun i => extendOp (Z:=Z) (F i)) := by
  obtain ⟨c,e,k⟩ := h
  exact ⟨c,e.spectator,fun i => (k i).side⟩

theorem Weighted.adapt {U : I → Type} [∀ i,Fintype (U i)] {G : ∀ i,U i → Op Y Z}
    (h : Weighted R F) (w : ∀ i,Weighted R (G i)) :
    Weighted R (fun j : Σ i,U i => (G j.1 j.2).comp (F j.1)) := by
  obtain ⟨c,b,k⟩ := h
  choose d r v using w
  have q (i j) : (d i j*c i) • ((G i j).comp (F i))=(d i j • G i j).comp (c i • F i) := by
    ext f t;simp [mul_assoc]
  refine ⟨fun t => d t.1 t.2*c t.1,?_,fun t => by rw [q];exact (v _ _).comp (k _)⟩
  intro f g;rw [Fintype.sum_sigma]
  simp only [q,LinearMap.comp_apply]
  exact (sum_congr rfl fun i _ => r i _ _).trans (b f g)

theorem Weighted.seq (h : Weighted R F) (w : Weighted R G) :
    Weighted R (fun t : I×J => (G t.2).comp (F t.1)) := by
  obtain ⟨c,b,k⟩ := h.adapt (U:=fun _ => J) (G:=fun _ => G) (fun _ => w)
  refine ⟨fun t => c ⟨t.1,t.2⟩,?_,fun t => k ⟨t.1,t.2⟩⟩
  intro f g
  have e := b f g;rw [Fintype.sum_sigma] at e
  rw [Fintype.sum_prod_type];exact e

theorem Weighted.rename (h : Weighted R F) (e : J ≃ I) :
    Weighted R (fun j => F (e j)) := by
  obtain ⟨c,b,k⟩ := h
  exact ⟨fun j => c (e j),fun f g => (e.sum_comp
    (fun i => bracket ((c i • F i) f) ((c i • F i) g))).trans (b _ _),fun j => k (e j)⟩

omit [Fintype X] [Fintype Y] in
theorem Dens.attach {v : Y → ℂ} (h : Dens R v) :
    Dens R (matrix (attach (X:=X) v)) := by
  rintro ⟨x,z⟩ ⟨y,t⟩
  change (point x z.1 * v z.2) * conj (point y t.1 * v t.2) ∈ R
  by_cases a : z.1=x <;> by_cases b : t.1=y <;> simp [point,a,b,h _ _]

omit [Fintype X] [Fintype Y] in
theorem Over.attach {v : Y → ℂ} (h : Over L v) :
    Over L (matrix (attach (X:=X) v)) := by
  obtain ⟨z,b,k⟩ := h
  refine ⟨z,b,fun ⟨x,y⟩ => ?_⟩
  change z*(point x y.1*v y.2)∈L
  by_cases e : y.1=x <;> simp [point,e,k]

end
end Synthesis
#print axioms Synthesis.Weighted.adapt
#print axioms Synthesis.Weighted.seq
#print axioms Synthesis.Dens.attach
