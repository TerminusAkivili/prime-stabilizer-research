import SpecMap
import OrderIsometry
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace Spectral
variable {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    {I J : Type} [Fintype I] [Fintype J] {A : Matrix N N ℂ} {B : Matrix M N ℂ}
variable {a : A.IsHermitian}

open SplitSquares (Chart)

theorem range_star (x : Upper p a → ℂ) (h : x∈(project p a).range) :
    star x∈(project p a).range := by
  obtain ⟨T,rfl⟩ := RingHom.mem_range.mp h
  exact ⟨_,project_star a T⟩

theorem range_trace (p : ℕ) [Fact p.Prime] (a : A.IsHermitian) :
    ∃ x∈(project p a).range,x+star x=1 := by
  obtain ⟨z,m,e⟩ := trace_one p
  let T := central A m
  have u : T+dagger a T=1 := by
    apply Subtype.ext
    change algebraMap ℂ (Matrix N N ℂ) z+(algebraMap ℂ _ z)ᴴ=1
    rw [scalar_star,← map_add,e,map_one]
  exact ⟨project p a T,⟨T,rfl⟩,by rw [← project_star,← (project p a).map_add,u,map_one]⟩

variable [Fintype (Upper p a)]

def expandBasis (h : InRing p A) (b : Basis I (D p) (pencil p A)) :
    (I → ℝ) ≃L[ℝ] (Upper p a → ℂ) :=
  (LinearEquiv.ofBijective _ (series_bij (a:=a) h b)).toContinuousLinearEquiv

theorem in_range (h : InRing p A) (b : Basis I (D p) (pencil p A)) (x : Upper p a → ℂ) :
    x∈(project p a).range ↔ ∀ i,(expandBasis (a:=a) h b).symm x i∈D p := by
  let L := expandBasis (a:=a) h b
  have eq (T : pencil p A) : L.symm (project p a T)=fun i => (b.equivFun T i).val :=
    L.symm_apply_eq.mpr (projects a b T)
  constructor
  · rintro ⟨T,rfl⟩ i
    change L.symm _ _∈D p
    rw [eq];exact (b.equivFun T i).property
  intro k
  let v (i : I) : D p := ⟨L.symm x i,k i⟩
  refine ⟨b.equivFun.symm v,L.symm.injective ?_⟩
  rw [eq,b.equivFun.apply_symm_apply]

theorem chart (h : InRing p A) (b : Basis I (D p) (pencil p A)) :
    Nonempty (Chart (D p) (project p a).range I) := by
  obtain ⟨v,g,u⟩ := range_trace p a
  exact ⟨⟨(expandBasis h b).symm,in_range h b,range_star,v,g,u⟩⟩

def act (h : InRing p A) (a : A.IsHermitian) : (project p a).range →+* Matrix N N ℂ :=
  (pencil p A).val.toRingHom.comp (identify h a).symm.toRingHom

theorem act_identify (h : InRing p A) (a : A.IsHermitian) (T : pencil p A) :
    act h a (identify h a T)=T.val :=
  congrArg Subtype.val ((identify h a).symm_apply_apply T)

theorem act_mem (h : InRing p A) (a : A.IsHermitian) (x : (project p a).range) :
    InRing p (act h a x) := elements h ((identify h a).symm x).property

omit [Fintype (Upper p a)] in
theorem act_star (h : InRing p A) (E : Chart (D p) (project p a).range I)
    (x : (project p a).range) : act h a (SplitSquares.adj E x)=(act h a x)ᴴ := by
  obtain ⟨T,rfl⟩ := (identify h a).surjective x
  have e : SplitSquares.adj E (identify h a T)=identify h a (dagger a T) :=
    Subtype.ext (project_star a T).symm
  rw [e,act_identify,act_identify];rfl

end Spectral

end
end Synthesis
#print axioms Synthesis.Spectral.chart
#print axioms Synthesis.Spectral.act_mem
#print axioms Synthesis.Spectral.act_star
