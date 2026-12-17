import SynthKron
import SynthWitness
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}

open AllOutcomes
variable {X Y : Type} [Fintype X] {c : X → ℂ} {t : Y → ℂ}

theorem Witness.good (h : Witness (K p) c z) (n : c≠0)
    (e : K p ≤ L) (a : z∈L) (b : conj z∈L) : z∈Synthesis.good L := by
  obtain ⟨A,d,u,v⟩ := h
  have k : K p ≤ Synthesis.good L := K_le (good_root (e (root_K p)))
  refine ⟨⟨z,a⟩,⟨conj z,b⟩,rfl,rfl,fun σ =>
    compatible σ c n (fun i j => ⟨_,e (d i j)⟩) (fun i j => ⟨_,e (K_star (d j i))⟩)
      _ _ u v (fun i j => good_apply (k (d j i)) σ rfl rfl)⟩

theorem finite_sub {M : Subfield ℂ} [FiniteDimensional ℚ M] (e : L≤M) :
    FiniteDimensional ℚ L := by
  let f : L →ₐ[ℚ] M := { __ := Subfield.inclusion e
                         commutes' := fun r => DFunLike.congr_fun (RingHom.ext_rat
                           ((Subfield.inclusion e).comp (algebraMap ℚ L)) (algebraMap ℚ M)) r }
  exact Module.Finite.of_injective f.toLinearMap f.injective

set_option synthInstance.maxHeartbeats 200000 in
theorem tower_finite (B : Subfield ℂ) [FiniteDimensional ℚ B]
    (M : IntermediateField B ℂ) [FiniteDimensional B M] : FiniteDimensional ℚ M.toSubfield := by
  letI : IsScalarTower ℚ B M := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  exact Module.Finite.trans B M

theorem multiplier_finite (p : ℕ) [Fact p.Prime] (n : c≠0) :
    FiniteDimensional ℚ (Multiplier (K p) c).toSubfield := by
  let M := Multiplier (K p) c
  letI : FiniteDimensional (K p) M := finite_field _ _ n
  exact tower_finite (K p) M

theorem common_of_normal (h : NormalTest (K p) c t) (n : c≠0) : Common p t := by
  have hw := (normal_iff (fun _ => K_star)).mp h
  let M := (Multiplier (K p) c).toSubfield
  letI : FiniteDimensional ℚ M := multiplier_finite p n
  let U := insert (root p) (Set.range t ∪ Set.range (fun i => conj (t i)))
  let L := Subfield.closure U
  have base : K p ≤ L := K_le (Subfield.subset_closure (Set.mem_insert _ _))
  have tL (i : Y) : t i∈L := Subfield.subset_closure (Set.mem_insert_of_mem _ (.inl ⟨i,rfl⟩))
  have cL (i : Y) : conj (t i)∈L :=
    Subfield.subset_closure (Set.mem_insert_of_mem _ (.inr ⟨i,rfl⟩))
  have d : L ≤ M := by
    apply Subfield.closure_le.mpr
    rintro z (rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact (Multiplier (K p) c).algebraMap_mem ⟨_,root_K p⟩
    · exact (paired (fun _ => K_star) (hw i)).1
    · exact (paired (fun _ => K_star) (hw i)).2
  refine ⟨L,⟨finite_sub d,Subfield.closure_le.mpr ?_⟩,base,tL⟩
  have u (i : Y) := (hw i).good n base (tL i) (cL i)
  rintro z (rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact good_root (base (root_K p))
  · exact u i
  · exact good_star (u i)

end
end Synthesis
#print axioms Synthesis.common_of_normal
