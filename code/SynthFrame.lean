import SynthCompositum
import SynthProjection
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}

open Weyl (Register)
variable {X I Y : Type} [Fintype X] [Fintype I] {t : Y → ℂ}

theorem reg_size (p n : ℕ) [Fact p.Prime] : Fintype.card (Register p n)=p^n := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]

theorem fit (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] :
    ∃ n,Nonempty (I ↪ Register p n) := by
  obtain ⟨n,d⟩ := pow_unbounded_of_one_lt (Fintype.card I) (Fact.out:p.Prime).one_lt
  exact ⟨n,Function.Embedding.nonempty_of_card_le (d.le.trans_eq (reg_size p n).symm)⟩

theorem Kron.padded (k : Kron L) (p : ℕ) [Fact p.Prime] :
    ∃ (n : ℕ) (a : Register p n → L),∀ y,∑ i,k.tr (a i) y • a i=y := by
  obtain ⟨I,_,a,h⟩ := k.frame
  obtain ⟨n,⟨e⟩⟩ := fit p I
  refine ⟨n,Function.extend e a 0,fun y => Eq.trans (Eq.symm ?_) (h y)⟩
  refine Fintype.sum_of_injective e e.injective _ _ (fun j g => ?_) (fun i => ?_)
  · rw [Function.extend_apply' _ _ _ g,Pi.zero_apply,smul_zero]
  · rw [e.injective.extend_apply]

theorem rat_mem (M : Subfield ℂ) (r : ℚ) : (r:ℂ)∈M := by
  rw [← map_ratCast M.subtype]
  exact (r:M).property

theorem Kron.catalyst (k : Kron L) (p : ℕ) [Fact p.Prime] :
    ∃ (n : ℕ) (c : Register p n → ℂ),c≠0 ∧ ∀ z∈L,Witness (K p) c z := by
  obtain ⟨n,a,h⟩ := k.padded p
  let c (i : Register p n) := (a i).val
  have e (y : L) : ∑ i,(k.tr (a i) y:ℂ)*c i=y.val := by
    have b := congrArg L.subtype (h y)
    simp only [map_sum,Algebra.smul_def,map_mul] at b
    exact b
  refine ⟨n,c,?_,fun z hz => ?_⟩
  · intro g
    have b := e 1
    simp [g] at b
  let x : L := ⟨_,hz⟩
  refine ⟨fun i j => (k.tr (a j) (x*a i):ℂ),fun _ _ => rat_mem _ _,
    fun i => e (x*a i),fun i => ?_⟩
  simp only [map_ratCast,k.tr_adj (a i) _ x]
  exact e (k.bar x*a i)

theorem normal_choice (t : Y → ℂ) (p : ℕ) [Fact p.Prime] :
    (∃ (n : ℕ) (c : Register p n → ℂ),c≠0 ∧ AllOutcomes.NormalTest (K p) c t) ↔ Joint t := by
  constructor
  · rintro ⟨n,c,h,e⟩
    exact common_iff.mp (common_of_normal e h)
  rintro ⟨L,k,h⟩
  obtain ⟨n,c,g,e⟩ := k.catalyst p
  exact ⟨n,c,g,(normal_iff (fun _ => K_star)).mpr (fun i => e _ (h i))⟩

end
end Synthesis
#print axioms Synthesis.normal_choice
#print axioms Synthesis.Kron.catalyst
