import SpecChart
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

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 680000 in
theorem strict (h : InRing p A) (a : A.IsHermitian) (T : pencil p A)
    (sym : T.val.IsHermitian) (pos : ∀ σ : pencil p A →+* ℂ,0<(σ T).re) :
    ∃ (J : Type) (_ : Fintype J) (V : J → pencil p A),
      T.val=∑ j,(V j).valᴴ*(V j).val := by
  obtain ⟨I,i,⟨b⟩⟩ := basis_exists h
  letI : Finite (Upper p a) := finite_upper b
  letI := Fintype.ofFinite (Upper p a)
  obtain ⟨E⟩ := chart (a:=a) h b
  have g : star (project p a T)=project p a T :=
    (project_star a T).symm.trans (congrArg (project p a) (Subtype.ext sym.eq))
  have e := SplitSquares.strict E (locality p) (project p a T) ⟨T,rfl⟩ g (fun x => pos (value x))
  obtain ⟨J,j,v,m,d⟩ := SplitSquares.list_of_squares e
  let V (k : J) := (identify h a).symm (⟨_,m k⟩ : (project p a).range)
  have l (k) : project p a (V k)=v k :=
    congrArg Subtype.val ((identify h a).apply_symm_apply ⟨_,m k⟩)
  have q : T=∑ k,dagger a (V k)*V k := by
    apply project_inj h a
    rw [map_sum,d]
    exact sum_congr rfl fun k _ => by
      rw [map_mul,project_star,l];rfl
  exact ⟨J,j,V,(congrArg (pencil p A).val q).trans (map_sum _ _ _)⟩

end Spectral

end
end Synthesis
#print axioms Synthesis.Spectral.strict
