import SynthDiscard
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
variable {c : X → ℂ} {t : Y → ℂ} {a₀ : Y} {all : Bool}

/-- Production by an instrument built exclusively from free operations
and copies of the supplied source. Success is tested on the complete
record, with a fixed acceptance set for all parameter values. -/
def Actual (s : Bench p) (c : X → ℂ) (t : Y → ℂ) (all : Bool) :=
  ∃ (I : Type) (_ : Fintype I) (F : s.Θ → I → Op X (Y×X)) (D : Finset I),
    Raw s F ∧
    (all=true → ∀ θ i,∃ y : Y → ℂ,F θ i c=pair y c) ∧
    ∀ θ,(∀ i∈D,∃ z : ℂ,F θ i c=z • pair t c) ∧ (∃ i∈D,F θ i c≠0)

theorem Actual.produce (h : Actual s c t all) : Produce s c t all := by
  obtain ⟨I,i,F,D,h,g,u⟩ := h
  exact ⟨I,i,F,D,h.net,g,u⟩

set_option maxHeartbeats 900000 in
theorem Produce.actual (h : Produce s c t all) (θ₀ : s.Θ) (e : Elementary p Y) :
    Actual s c t all := by
  obtain ⟨I,i,F,D,h,g,u⟩ := h
  obtain ⟨P,_,_,a,_,l,r⟩ := h.prepare θ₀
  obtain ⟨J,j,b,E,m,d⟩ := l
  obtain ⟨H,v,k,n,w⟩ := r.run
  obtain ⟨L,o,safe⟩ := Raw.skip s X P e (u θ₀).2.choose
  let G (j : J) := if j∈E then H else L
  have q : ∀ j,Raw s (G j) := fun j => by unfold G;split <;> assumption
  have ready := ((m X).adapt (M:=fun _ => I×P) (G:=G) q).rename
    (Equiv.sigmaEquivProd J (I×P)).symm
  refine ⟨J×I×P,inferInstance,_,E ×ˢ (D ×ˢ univ),ready,?_,fun θ => ⟨?_,?_⟩⟩
  · rintro h₀ θ ⟨j,i,r⟩
    change ∃ y : Y → ℂ,G j θ (i,r) (pair c (b θ j))=pair y c
    by_cases a₁ : j∈E
    · obtain ⟨z,b₁⟩ := (d θ).1 j a₁
      obtain ⟨y,t₁⟩ := g h₀ θ i
      exact ⟨(z*v i r) • y,by unfold G;rw [if_pos a₁,b₁,w,t₁,left_pair]⟩
    unfold G;rw [if_neg a₁];exact safe _ _ _ _
  · rintro ⟨j,i,r⟩ hi
    obtain ⟨a₁,b₁⟩ := mem_product.mp hi
    obtain ⟨z,a₂⟩ := (d θ).1 j a₁
    obtain ⟨x,t₁⟩ := (u θ).1 i (mem_product.mp b₁).1
    refine ⟨(z*v i r)*x,?_⟩
    change G j θ (i,r) (pair c (b θ j))=_
    unfold G;rw [if_pos a₁,a₂,w,t₁,smul_smul]
  obtain ⟨j,a₁,a₂⟩ := (d θ).2
  obtain ⟨z,a₃⟩ := (d θ).1 j a₁
  obtain ⟨i,b₁,b₂⟩ := (u θ).2
  have nz : z≠0 := fun u => a₂ (by rw [a₃,u,zero_smul])
  obtain ⟨r,r₁⟩ := Function.ne_iff.mp (n i)
  refine ⟨(j,i,r),mem_product.mpr ⟨a₁,mem_product.mpr ⟨b₁,mem_univ _⟩⟩,?_⟩
  change G j θ (i,r) (pair c (b θ j))≠0
  unfold G;rw [if_pos a₁,a₃,w]
  exact smul_ne_zero (mul_ne_zero nz r₁) b₂

theorem actual_iff (θ₀ : s.Θ) (e : Elementary p Y) :
    Actual s c t all ↔ Produce s c t all := ⟨Actual.produce,fun h => h.actual θ₀ e⟩

theorem certain_iff :
    Certain p c t ↔ ∃ (I : Type) (_ : Fintype I) (F : (cubes p).Θ → I → Op X (Y×X)),
      Raw (cubes p) F ∧ ∀ i,∃ z : ℂ,F () i c=z • pair t c := by
  constructor
  · rintro ⟨I,i,F,h,g⟩;exact ⟨I,i,F,raw_cubes h,g⟩
  rintro ⟨I,i,F,h,g⟩;exact ⟨I,i,F,h.net,g⟩

end
end Synthesis
#print axioms Synthesis.actual_iff
#print axioms Synthesis.certain_iff
