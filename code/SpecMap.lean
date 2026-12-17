import SpecDetect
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

def project (p : ℕ) [Fact p.Prime] {A : Matrix N N ℂ} (a : A.IsHermitian) :
    pencil p A →+* (Upper p a → ℂ) where
  toFun T x := value x T
  map_zero' := funext fun x => (value x).map_zero
  map_one' := funext fun x => (value x).map_one
  map_add' _ _ := funext fun x => (value x).map_add _ _
  map_mul' _ _ := funext fun x => (value x).map_mul _ _

theorem project_star (a : A.IsHermitian) (T : pencil p A) :
    project p a (dagger a T)=star (project p a T) := funext fun x => ev_star x.val T

def series (a : A.IsHermitian) (b : Basis I (D p) (pencil p A)) :
    (I → ℝ) →ₗ[ℝ] (Upper p a → ℂ) where
  toFun u x := ∑ i,(u i:ℂ)*value x (b i)
  map_add' u v := by funext x;simp [add_mul,sum_add_distrib]
  map_smul' r u := by
    funext x
    change (∑ i,((r*u i:ℝ):ℂ)*value x (b i))=r • (∑ i,(u i:ℂ)*value x (b i))
    rw [Complex.real_smul,Finset.mul_sum];simp only [Complex.ofReal_mul,mul_assoc]

theorem projects (a : A.IsHermitian) (b : Basis I (D p) (pencil p A)) (T : pencil p A) :
    project p a T=series a b (fun i => (b.equivFun T i).val) :=
  funext fun x => hom_sum b T (value x)

theorem series_inj (h : InRing p A) (a : A.IsHermitian) (b : Basis I (D p) (pencil p A)) :
    Function.Injective (series a b) :=
  LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun _ e =>
    zero_combo (b:=b) h a (fun x => congrFun e x)))

theorem series_bij [Fintype (Upper p a)] (h : InRing p A) (b : Basis I (D p) (pencil p A)) :
    Function.Bijective (series a b) := by
  have u := series_inj h a b
  have e := (LinearMap.finrank_le_finrank_of_injective u).antisymm (upper_bound b)
  exact ⟨u,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp u⟩

theorem project_inj (h : InRing p A) (a : A.IsHermitian) :
    Function.Injective (project p a) := by
  obtain ⟨I,i,⟨b⟩⟩ := basis_exists h
  intro T V e
  rw [projects a b,projects a b V] at e
  exact b.equivFun.injective (funext fun i => Subtype.ext (congrFun (series_inj h a b e) i))

def identify (h : InRing p A) (a : A.IsHermitian) :
    pencil p A ≃+* (project p a).range :=
  RingEquiv.ofBijective (project p a).rangeRestrict
    ⟨fun _ _ e => project_inj h a (congrArg Subtype.val e),(project p a).rangeRestrict_surjective⟩

theorem identify_apply (h : InRing p A) (a : A.IsHermitian) (T : pencil p A) :
    (identify h a T).val=project p a T := rfl

end Spectral

end
end Synthesis
#print axioms Synthesis.Spectral.series_bij
#print axioms Synthesis.Spectral.project_inj
#print axioms Synthesis.Spectral.identify_apply
