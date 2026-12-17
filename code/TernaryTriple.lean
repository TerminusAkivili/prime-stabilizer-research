import TernaryMagic

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

open AbelPauli RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {k h : Fin r → V n} {s t : W r} {v x z : V n} {f g : W n → ℂ}
    {K : AddSubgroup (Label (W n))}

variable {y y' : Q → ℂ} {m : ℤ} {A : Op (W n) Q} {a : Good k} {p : L}

open StrangePhase
open StrangeCubic (Three T U Flat Same)
variable {u u' : T}

def ket (u : T) (i : Q) := if i 0=0 then u.x else if i 0=1 then u.y else u.z

@[simp] theorem ket0 (u : T) : ket u (wire 0)=u.x := rfl
@[simp] theorem ket1 (u : T) : ket u (wire 1)=u.y := rfl
@[simp] theorem ket2 (u : T) : ket u (wire 2)=u.z := rfl

theorem ket_ext {y z : Q → ℂ} (a : y (wire 0)=z (wire 0))
    (b : y (wire 1)=z (wire 1)) (c : y (wire 2)=z (wire 2)) : y=z := by
  funext i
  obtain ⟨x,rfl⟩ := wire.surjective i
  rcases casesF x with rfl|rfl|rfl
  · exact a
  · exact b
  · exact c

theorem unit_test (x : ℂ) : U x ↔ ‖x‖=1 := by
  rw [StrangeCubic.U,Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_one,
    Complex.ofReal_inj]
  exact ⟨fun h => (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [h,one_pow]),
    fun h => by rw [h,one_pow]⟩

theorem ket_norm (a : Flat u) (i : Q) : ‖ket u i‖=1 := by
  obtain ⟨x,rfl⟩ := wire.surjective i
  rcases casesF x with rfl|rfl|rfl
  · exact (unit_test _).mp a.1
  · exact (unit_test _).mp a.2.1
  · exact (unit_test _).mp a.2.2

theorem ket_mass (a : Flat u) : mass (ket u)=3 := by simp [mass,ket_norm a,Q]
theorem ket_ne (a : Flat u) : ket u≠0 := by
  intro z;have e := ket_mass a;rw [(mass_zero _).mpr z] at e;norm_num at e

theorem ket_flat (a : Flat u) : level (ket u) :=
  fun i j => (ket_norm a i).trans (ket_norm a j).symm

theorem ket_clock (a : Flat u) : profile (ket u) dz=0 :=
  (clock_flat (ket_ne a)).mpr (ket_flat a)

theorem represent (h : y≠0) (a : level y) : ∃ u : T,Flat u ∧ Orbit y (ket u) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  let c := (y j)⁻¹
  have e : y j≠0 := hj
  have b (i : Q) : U (c*y i) := by
    rw [unit_test,norm_mul,a i j,norm_inv,inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)]
  exact ⟨⟨c*y (wire 0),c*y (wire 1),c*y (wire 2)⟩,⟨b _,b _,b _⟩,
    ⟨.idGate _,c,inv_ne_zero e,ket_ext rfl rfl rfl⟩⟩

theorem equatorial.flatFrame (h : equatorial y) : ∃ u : T,Flat u ∧ Orbit y (ket u) := by
  obtain ⟨n,_,T,q⟩ := h
  obtain ⟨u,a,b⟩ := represent (T.ne n) q
  exact ⟨u,a,(Orbit.gate T y).trans b⟩

end

end Ternary
#print axioms Ternary.equatorial.flatFrame
#print axioms Ternary.ket_mass
