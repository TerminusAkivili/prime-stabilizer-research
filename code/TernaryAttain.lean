import TernaryPowers
import TernaryDensity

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

theorem arrange (r : ℕ) : ∃ E : W (6*r) ≃+ (Fin r → W 6),
    (Clifford.rename E).map (rawTensor (6*r))=Fidelity.power (Fin r) (rawTensor 6) := by
  let e : Fin r × Fin 6 ≃ Fin (6*r) := Fintype.equivOfCardEq (by simp [mul_comm])
  let E : W (6*r) ≃+ (Fin r → W 6) :=
    { (e.symm.arrowCongr (Equiv.refl F)).trans (Equiv.curry _ _ F) with
      map_add' := fun _ _ => rfl }
  refine ⟨E,?_⟩
  funext x
  obtain ⟨x,rfl⟩ := E.surjective x
  change rawTensor _ (E.symm (E x))=_
  rw [AddEquiv.symm_apply_apply,rawTensor,Fidelity.power,
    ← Equiv.prod_comp e (fun i => rawS (x i)),Fintype.prod_prod_type]
  rfl

theorem unit_factor (r : ℕ) : Weyl.amplitude (rawTensor r)≠0 :=
  Weyl.amp_ne (fun e => (show (2:ℝ)^r≠0 by positivity)
    ((mass_rawTensor r).symm.trans ((mass_zero _).mpr e)))

theorem parallel_raw (r : ℕ) :
    ∃ (A : Op (W (6*r)) (Fin r → Q)) (c : ℂ),Safe A ∧ c≠0 ∧
      A (rawTensor (6*r))=Fidelity.power (Fin r) (c • ket (tilted ξ)) := by
  obtain ⟨B,c,h,n,e⟩ := (reaches_iff (n:=6) (by decide) (by decide) .T).mpr
    ⟨by decide,Or.inr rfl⟩
  have p : B (rawTensor 6)=(Weyl.amplitude (rawTensor 6)*c) • ket (tilted ξ) := by
    rw [mul_smul,show ket (tilted ξ)=ket (goal .T) from rfl,← e,← map_smul,strange,Weyl.restore]
  let G := together (I:=Fin r) (fun _ => B)
  have k : Safe G := by
    have t := together_safe (I:=Fin r) (fun _ => B) (fun _ => h.safe)
    convert t using 1
  have u : G (Fidelity.power (Fin r) (rawTensor 6))=Fidelity.power (Fin r) (B (rawTensor 6)) :=
    together_on (fun _ => B) (fun _ => rawTensor 6)
  obtain ⟨E,a⟩ := arrange r
  refine ⟨_,_,k.comp (Clifford.rename E).safe,mul_ne_zero (unit_factor 6) n,?_⟩
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,a,u,p]

theorem reach_powers (r : ℕ) : Reaches (6*(r+1)) (phaseState (ξ^(r+1))) := by
  obtain ⟨A,c,h,n,e⟩ := parallel_raw (r+1)
  let B := (agree r).comp A
  let z := (Weyl.amplitude (rawTensor (6*(r+1))))⁻¹*c^(r+1)
  have nz : z≠0 := mul_ne_zero (inv_ne_zero (unit_factor _)) (pow_ne_zero _ n)
  have g : B (strange (6*(r+1)))=z • ket (tilted (ξ^(r+1))) := by
    rw [strange,Weyl.normalize,map_smul,show B=(agree r).comp A from rfl,LinearMap.comp_apply,e,
      equal_raw,smul_smul]
  have q : U (ξ^(r+1)) := by rw [StrangeCubic.U,map_pow,← mul_pow,unitXi,one_pow]
  have k : B≠0 := by
    intro a
    exact smul_ne_zero nz (ket_ne (flat_tilted q)) (g.symm.trans (by rw [a];rfl))
  have l := Live.mk ((agree_branch r).safe.comp h) k
  obtain ⟨d,b,p⟩ := l.postselect (elementary _) (elementary 1)
  have m : normal3≠0 := by unfold normal3;exact inv_ne_zero (by exact_mod_cast
    (show Real.sqrt 3≠0 by positivity))
  refine ⟨_,d*z/normal3,p,div_ne_zero (mul_ne_zero b nz) m,?_⟩
  rw [LinearMap.smul_apply,g,smul_smul,phaseState,smul_smul,div_mul_cancel₀ _ m]

theorem phase_density (z : ℂ) (u : ‖z‖=1) {ε : ℝ} (h : 0<ε) :
    ∃ (n : ℕ) (w : ℂ), 0<n ∧ ‖w‖=1 ∧ ‖z-w‖<ε ∧ Reaches n (phaseState w) := by
  obtain ⟨r,t⟩ := close_power z u h
  exact ⟨_,_,by positivity,by rw [norm_pow,(unit_test _).mp unitXi,one_pow],t,reach_powers r⟩

end

end Ternary
#print axioms Ternary.parallel_raw
#print axioms Ternary.phase_density
