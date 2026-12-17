import QuadraticFlags
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
namespace Qubit
open Weyl (Register)
open Complex
variable {d l : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

open Fidelity (mass_zero mass_scale)
variable [AddCommGroup X] {c : X → ℂ} {ρ : ℝ}

/-- The very same fixed supply protocol returns c on each fine outcome
and has total probability ρ on a fixed accepted subset of those outcomes. -/
def Attains (c : X → ℂ) (d : ℕ) (ρ : ℝ) :=
  ∃ (r : ℕ) (J : Type) (_ : Fintype J) (F : (cubes 2).Θ → J → Op X (Bit×X)) (D : Finset J),
    Allot (cubes 2) r F ∧ (∀ j,∃ y : Bit → ℂ,F () j c=pair y c) ∧
    (∀ j∈D,∃ z : ℂ,F () j c=z • pair (ray d) c) ∧ ∑ j∈D,mass (F () j c)=ρ

theorem Attains.protocol (h : Attains c d ρ) (n : 0<ρ) :
    Protocol (cubes 2) c (ray d) true := by
  obtain ⟨r,J,j,F,D,u,w,k,e⟩ := h
  refine ⟨r,J,j,F,D,u,fun _ ⟨⟩ => w,fun ⟨⟩ => ⟨k,?_⟩⟩
  by_contra! a
  exact n.ne' (e.symm.trans (sum_eq_zero (fun i b => (mass_zero _).mpr (a i b))))

theorem Attains.sure (h : Attains c d 1) (b : mass c=1) :
    Prepares 2 c (state d) := by
  obtain ⟨r,J,j,F,D,u,_,k,e⟩ := h
  have g := (u.raw.net.balanced ()).total c
  rw [b,← sum_add_sum_compl D,e,add_eq_left] at g
  have v := (sum_eq_zero_iff_of_nonneg (fun _ _ => mass_nonneg _)).mp g
  have t : Certain 2 c (ray d) := by
    refine ⟨J,j,F,u.raw.net,fun i => ?_⟩
    by_cases a : i∈D
    · exact k i a
    exact ⟨0,by rw [zero_smul];exact (mass_zero _).mp (v i (mem_compl.mpr a))⟩
  exact (prepares_iff b (state_unit d)).mpr (t.rescale _ (inv_ne_zero (Weyl.amp_ne (nz_vec _))))

variable {Z : Type} [AddCommGroup Z] [Fintype Z]

theorem from_flags {W : Op X (Z×Bit×X)} {v : Z → Bit → ℂ}
    (h : Gate (cubes 2) W) (u : Preserves W) (m : mass c=1)
    (e : ∀ z,rows z (W c)=pair (v z) c) (w : v 0=amp l • ray d) :
    Attains c d (((d:ℝ)+1)/2^l) := by
  obtain ⟨J,j,F,a,q,g,r⟩ := h.distribution u
  obtain ⟨t,b⟩ := ((raw_cubes q).seq (.free .read)).allot
  let D : Finset (J×Z) := univ ×ˢ {0}
  have eq (i z) : ((rows z).comp (F () i)) c=a () i • pair (v z) c := by
    rw [LinearMap.comp_apply,g,LinearMap.smul_apply,map_smul,e]
  have on_zero (i) : ((rows 0).comp (F () i)) c=a () i • (amp l • pair (ray d) c) := by
    rw [eq,w,Synthesis.left_pair (amp l)]
  refine ⟨t,J×Z,inferInstance,_,D,b,?_,?_,?_⟩
  · rintro ⟨i,z⟩;exact ⟨_,(eq i z).trans (Synthesis.left_pair _ _ _)⟩
  · rintro ⟨i,z⟩ hz
    have a₀ : z=0 := mem_singleton.mp (mem_product.mp hz).2
    subst z
    exact ⟨_,(on_zero i).trans (smul_smul _ _ _)⟩
  dsimp only [D]
  rw [sum_product]
  simp only [sum_singleton,on_zero,mass_scale,mass_pair,ray_mass,m,amp_mass,mul_one,← sum_mul,
    r,one_mul]
  rw [div_eq_mul_inv,mul_comm]

end Qubit

end
end Synthesis
#print axioms Synthesis.Qubit.Attains.protocol
#print axioms Synthesis.Qubit.Attains.sure
#print axioms Synthesis.Qubit.from_flags
