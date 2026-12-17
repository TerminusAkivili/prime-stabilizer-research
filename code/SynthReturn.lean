import SynthSound
import AbelPartial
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

/-- The catalyst and target are nonzero representatives of rays. The same
finite circuit and acceptance set are used for every parameter value.
With full return the residual target can be arbitrary on failure. -/
def Produce (s : Bench p) (c : X → ℂ) (t : Y → ℂ) (all : Bool) :=
  ∃ (I : Type) (_ : Fintype I) (F : s.Θ → I → Op X (Y×X)) (D : Finset I),
    Net s F ∧
    (all=true → ∀ θ i,∃ y : Y → ℂ,F θ i c=pair y c) ∧
    ∀ θ,(∀ i∈D,∃ z : ℂ,F θ i c=z • pair t c) ∧ (∃ i∈D,F θ i c≠0)

def Certain (p : ℕ) [Fact p.Prime] (c : X → ℂ) (t : Y → ℂ) :=
  ∃ (I : Type) (_ : Fintype I) (F : (cubes p).Θ → I → Op X (Y×X)),
    Net (cubes p) F ∧ ∀ i,∃ z : ℂ,F () i c=z • pair t c

omit [Fintype X] [AddCommGroup X] [AddCommGroup Y] in
theorem return_of_pure {y : Y×X → ℂ} (n : c≠0)
    (h : PureMarginal (fun i j => y (i,j)) c) : ∃ v : Y → ℂ,y=pair v c := by
  choose v k using h.refine n
  exact ⟨v,funext fun ⟨i,j⟩ => congrFun (k i) j⟩

omit [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y] in
theorem left_pair (z : ℂ) (t : Y → ℂ) (c : X → ℂ) :
    z • pair t c=pair (z • t) c := by
  funext i;simp [pair,mul_assoc]

theorem Net.exists_record (h : Net s F) (θ : s.Θ) (n : f≠0) : ∃ i,F θ i f≠0 := by
  by_contra! k
  have a := (h.balanced θ).total f
  exact n ((mass_zero _).mp (a.symm.trans (sum_eq_zero fun i _ => (mass_zero _).mpr (k i))))

theorem Certain.produce (h : Certain p c t) (n : c≠0) : Produce (cubes p) c t true := by
  obtain ⟨I,u,F,q,b⟩ := h
  refine ⟨I,u,F,univ,q,?_,?_⟩
  · rintro _ ⟨⟩ i
    obtain ⟨z,g⟩ := b i
    exact ⟨_,g.trans (left_pair _ _ _)⟩
  rintro ⟨⟩
  obtain ⟨i,k⟩ := q.exists_record () n
  exact ⟨fun i _ => b i,i,mem_univ _,k⟩

theorem Produce.success (h : Produce s c t all) (θ : s.Θ) :
    ∃ (I : Type) (_ : Fintype I) (F : s.Θ → I → Op X (Y×X)) (i : I)
      (z : ℂ),Net s F ∧ z≠0 ∧ F θ i c=z • pair t c := by
  obtain ⟨I,u,F,D,k,_,w⟩ := h
  obtain ⟨i,b,g⟩ := (w θ).2
  obtain ⟨z,d⟩ := (w θ).1 _ b
  exact ⟨I,u,F,i,z,k,fun e => g (by rw [d,e,zero_smul]),d⟩

theorem Produce.returns (h : Produce s c t all) (θ : s.Θ) (e : Elementary p X)
    (b : K p≤L) (m : Over L (s.state θ)) : FieldReturn.Returns L c t := by
  obtain ⟨I,_,F,i,z,q,n,r⟩ := h.success θ
  obtain ⟨v,u,w⟩ := q.over θ e b m i
  let D (a : Y) (x y : X) : L := ⟨_,w (y,a,x)⟩
  refine ⟨v*z,mul_ne_zero u n,D,fun a x => ?_⟩
  change ∑ y,v*matrix (F θ i) (y,a,x)*c y=_
  simp only [mul_assoc v,← mul_sum,← entry_sum,r,Pi.smul_apply,smul_eq_mul,pair]
  ring

end
end Synthesis
#print axioms Synthesis.return_of_pure
#print axioms Synthesis.Certain.produce
#print axioms Synthesis.Produce.returns
