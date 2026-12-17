import SynthBudget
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

def Protocol (s : Bench p) (c : X → ℂ) (t : Y → ℂ) (all : Bool) :=
  ∃ (n : ℕ) (I : Type) (_ : Fintype I) (F : s.Θ → I → Op X (Y×X)) (D : Finset I),
    Allot s n F ∧
    (all=true → ∀ θ i,∃ y : Y → ℂ,F θ i c=pair y c) ∧
    ∀ θ,(∀ i∈D,∃ z : ℂ,F θ i c=z • pair t c) ∧ (∃ i∈D,F θ i c≠0)

theorem protocol_iff (θ₀ : s.Θ) (e : Elementary p Y) :
    Protocol s c t all ↔ Produce s c t all := by
  rw [← actual_iff θ₀ e];constructor
  · rintro ⟨_,I,i,F,D,h,u,k⟩;exact ⟨I,i,F,D,h.raw,u,k⟩
  rintro ⟨I,i,F,D,h,u,k⟩
  obtain ⟨m,r⟩ := h.allot
  exact ⟨m,I,i,F,D,r,u,k⟩

def Projective (s : Bench p) (A : Op X Y) :=
  ∃ (n : ℕ) (I : Type) (_ : Fintype I) (F : s.Θ → I → Op X Y) (D : Finset I),
    Allot s n F ∧
    ∀ θ,(∀ i∈D,∃ z : ℂ,F θ i=z • A) ∧ ∃ i∈D,∃ z : ℂ,z≠0 ∧ F θ i=z • A

theorem PostMap.realize (h : PostMap s A) (θ₀ : s.Θ) : Projective s A := by
  obtain ⟨I,i,F,D,h,u⟩ := h
  obtain ⟨P,_,_,a,_,l,r⟩ := h.prepare θ₀
  obtain ⟨J,j,b,E,m,d⟩ := l
  obtain ⟨H,v,k,n,w⟩ := r.run
  obtain ⟨N,t⟩ := ((m X).seq k).allot
  refine ⟨N,J×I×P,inferInstance,_,E ×ˢ (D ×ˢ univ),t,fun θ => ?_⟩
  have g (j i r) {z x : ℂ} (e : b θ j=z • a) (l : F θ i=x • A) :
      (H θ (i,r)).comp (attach (b θ j))=((z*v i r)*x) • A := by
    apply basis_ext;intro t
    change H θ (i,r) (pair (point t) (b θ j))=_
    rw [e,w,l,LinearMap.smul_apply,smul_smul];rfl
  constructor
  · rintro ⟨j,i,r⟩ hi
    obtain ⟨a₁,b₁⟩ := mem_product.mp hi
    obtain ⟨z,a₂⟩ := (d θ).1 j a₁
    obtain ⟨x,t₁⟩ := (u θ).1 i (mem_product.mp b₁).1
    exact ⟨_,g j i r a₂ t₁⟩
  obtain ⟨j,a₁,a₂⟩ := (d θ).2
  obtain ⟨z,a₃⟩ := (d θ).1 j a₁
  obtain ⟨i,b₁,x,b₂,b₃⟩ := (u θ).2
  have nz : z≠0 := fun u => a₂ (by rw [a₃,u,zero_smul])
  obtain ⟨r,r₁⟩ := Function.ne_iff.mp (n i)
  exact ⟨(j,i,r),mem_product.mpr ⟨a₁,mem_product.mpr ⟨b₁,mem_univ _⟩⟩,_,
    mul_ne_zero (mul_ne_zero nz r₁) b₂,g j i r a₃ b₃⟩

theorem FieldModel.projective (h : FieldModel s L) (e : Elementary p X)
    (d : Elementary p Y) (m : ∀ i,matrix A i∈L) : Projective s A :=
  (h.sufficient e d m).realize h.test.choose

end
end Synthesis
#print axioms Synthesis.protocol_iff
#print axioms Synthesis.FieldModel.projective
