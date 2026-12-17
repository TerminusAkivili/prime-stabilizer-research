import SpecPairs
import SpecGram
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

variable {b : Basis I (D p) (pencil p A)}

def entries (h : InRing p A) : pencil p A →+ (N×N → K p) where
  toFun T i := inField h T i.1 i.2
  map_zero' := by funext i;rw [map_zero];rfl
  map_add' _ _ := by funext i;rw [(inField h).map_add];rfl

omit [Fintype I] in
theorem independent_entries (h : InRing p A) (b : Basis I (D p) (pencil p A)) :
    LinearIndependent ℚ (fun i => entries h (b i)) := by
  have c : LinearIndependent ℤ b := b.linearIndependent.restrict_scalars
    (by intro x y e;simp only [zsmul_eq_mul,mul_one] at e;exact Int.cast_injective e)
  have q : Function.Injective (entries h) := by
    intro x y g
    exact Subtype.ext (Matrix.ext fun i j => congrArg Subtype.val (congrFun g (i,j)))
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).mp
    (c.map' (entries h).toIntLinearMap (LinearMap.ker_eq_bot.mpr q))

theorem all_characters {u : I → ℝ}
    (z : ∀ x : Upper p a,∑ i,(u i:ℂ)*value x (b i)=0)
    (t : Character p a) : ∑ i,(u i:ℂ)*ev t (b i)=0 := by
  obtain ⟨x,rfl|rfl⟩ := images t
  · exact z x
  have w := congrArg conj (z x)
  simp only [map_sum,map_mul,Complex.conj_ofReal,map_zero] at w
  exact w

theorem detect (h : InRing p A) (a : A.IsHermitian) {u : I → ℂ}
    (z : ∀ t : Character p a,∑ i,u i*ev t (b i)=0)
    (σ : Place p) : ∑ i,u i • place h σ (b i)=0 := by
  apply Matrix.toEuclideanLin.injective
  rw [map_zero]
  apply (place_hermitian h a σ).eigenvectorBasis.toBasis.ext
  intro j
  obtain ⟨t,k⟩ := eigen_character h a σ j
  have e : (∑ i,u i • place h σ (b i)) *ᵥ spectral h a σ j=0 := by
    rw [sum_mulVec]
    simp only [smul_mulVec,k,smul_smul,← Finset.sum_smul,z,zero_smul]
  exact PiLp.ext fun i => congrFun e i

theorem zero_combo (h : InRing p A) (a : A.IsHermitian) {u : I → ℝ}
    (z : ∀ x : Upper p a,∑ i,(u i:ℂ)*value x (b i)=0) : u=0 := by
  have d := detect h a (all_characters z)
  have k : (fun i => (u i:ℂ))=0 := by
    apply separated (base_kron p) (independent_entries h b)
    rintro ⟨i,j⟩ σ
    have m := congrArg (fun x : Matrix N N ℂ => x i j) (d σ)
    simp only [Matrix.sum_apply] at m
    exact m
  exact funext fun i => Complex.ofReal_eq_zero.mp (congrFun k i)

end Spectral

end
end Synthesis
#print axioms Synthesis.Spectral.independent_entries
#print axioms Synthesis.Spectral.detect
#print axioms Synthesis.Spectral.zero_combo
