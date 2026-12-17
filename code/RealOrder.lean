import SpecCount
import RealPairing
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace RealLift
variable {I J : Type} [Fintype I] [Fintype J] {v : I → L} {M : Matrix I I ℝ}

theorem D_sub (p : ℕ) [Fact p.Prime] (L : Subfield ℂ) (x : D p) : (x.val:ℂ)∈L := by
  obtain ⟨n,a,e⟩ := (locality p).den _ x.property
  have t : (x.val:ℂ)=(a:ℂ)/(p:ℂ)^n := by
    apply (eq_div_iff (pow_ne_zero n (by exact_mod_cast (Fact.out:p.Prime).ne_zero : (p:ℂ)≠0))).mpr
    simpa using congrArg Complex.ofReal e
  rw [t];exact L.div_mem (by simp) (L.pow_mem (by simp) _)

abbrev monogenic (p : ℕ) (z : ℂ) := Algebra.adjoin (D p) ({z}:Set ℂ)

theorem scalar_closed (p : ℕ) [Fact p.Prime] (e : z∈L) {w : ℂ} (h : w∈monogenic p z) :
    w∈L := by
  induction h using Algebra.adjoin_induction with
  | mem _ u => rw [Set.mem_singleton_iff] at u;rwa [u]
  | algebraMap x => exact D_sub p L x
  | add _ _ _ _ a b => exact L.add_mem a b
  | mul _ _ _ _ a b => exact L.mul_mem a b

def incl (p : ℕ) [Fact p.Prime] (e : z∈L) : monogenic p z →+* L where
  toFun x := ⟨_,scalar_closed p e x.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

omit [Fintype I] in
theorem basis_in (e : z∈L) (b : Basis I (D p) (monogenic p z)) :
    LinearIndependent ℚ (fun i => incl p e (b i)) := by
  have h : LinearIndependent ℤ b := b.linearIndependent.restrict_scalars
    (by intro x y k;simp only [zsmul_eq_mul,mul_one] at k;exact Int.cast_injective k)
  have q : Function.Injective (incl p e) := fun x y g => Subtype.ext (congrArg (fun a : L => a.val) g)
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).mp
    (h.map' (incl p e).toAddMonoidHom.toIntLinearMap (LinearMap.ker_eq_bot.mpr q))

def Represents (x : L) (v : I → L) (M : Matrix I I ℝ) :=
  ∀ σ : L →ₐ[ℚ] ℂ,∀ j,∑ i,(M i j:ℂ)*σ (v i)=σ x*σ (v j)

set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 800000 in
theorem represent_of_basis (e : z∈L) (b : Basis I (D p) (monogenic p z)) :
    ∃ (I : Type) (_ : Fintype I) (v : I → L) (M : Matrix I I ℝ),
      LinearIndependent ℚ v ∧ v≠0 ∧ Gram.Internal p M ∧ Represents (⟨z,e⟩:L) v M := by
  let y : monogenic p z := ⟨z,Algebra.subset_adjoin rfl⟩
  let m (i j : I) := b.repr (y*b j) i
  let M := Matrix.of fun i j => (m i j).val
  refine ⟨I,inferInstance,_,M,basis_in e b,?_,fun i j => (m i j).property,?_⟩
  · intro d
    have u (i : I) : b i=0 :=
      Subtype.ext (congrArg (fun t : L => t.val) (congrFun d i))
    have k := b.sum_repr 1
    simp only [u,smul_zero,sum_const_zero] at k
    exact zero_ne_one k
  intro σ j
  let f := σ.toRingHom.comp (incl p e)
  exact (Spectral.hom_sum (p:=p) (C:=↥(monogenic p z)) b (y*b j) f).symm.trans (f.map_mul _ _)

set_option maxHeartbeats 680000 in
theorem represent (e : z∈L) (h : IsIntegral (D p) z) :
    ∃ (I : Type) (_ : Fintype I) (v : I → L) (M : Matrix I I ℝ),
      LinearIndependent ℚ v ∧ v≠0 ∧ Gram.Internal p M ∧ Represents (⟨z,e⟩:L) v M := by
  let T := monogenic p z
  letI : Module.Finite (D p) T := Algebra.finite_adjoin_simple_of_isIntegral h
  letI : IsTorsionFree (D p) T := IsTorsionFree.of_smul_eq_zero (by
    intro r x q
    have d : (r.val:ℂ)*x.val=0 := congrArg Subtype.val q
    exact (mul_eq_zero.mp d).imp (fun u => Subtype.ext (Complex.ofReal_eq_zero.mp u)) Subtype.ext)
  letI : Free (D p) T := Module.free_of_finite_type_torsion_free'
  exact represent_of_basis (p:=p) e (Module.finBasis (D p) T)

end RealLift

end
end Synthesis
#print axioms Synthesis.RealLift.basis_in
#print axioms Synthesis.RealLift.represent
