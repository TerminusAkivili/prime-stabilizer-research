import TernaryInjection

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

def gaps (l : ℕ) : (Fin (l+1) → Q) ≃+ (Fin l → Q) × Q where
  toFun y := (fun i => y i.succ-y 0,y 0)
  invFun p := Fin.cons (α:=fun _ => Q) p.2 (fun i => p.1 i+p.2)
  left_inv y := by
    funext i;exact Fin.cases (by simp) (fun j => by simp) i
  right_inv y := by simp
  map_add' y z := by
    refine Prod.ext (funext fun i => ?_) rfl
    simp;abel

def agree (l : ℕ) : Op (Fin (l+1) → Q) Q :=
  (AbelPauli.rows 0).comp (Clifford.rename (gaps l)).map.toLinearMap

theorem agree_branch (l : ℕ) : Branch 3 (agree l) :=
  (Schedule.read.single 0).comp (Branch.turn _ (.rename (gaps _)))

theorem agree_at (l : ℕ) (u : (Fin (l+1) → Q) → ℂ) (x : Q) :
    agree l u x=u (fun _ => x) := by
  change u ((gaps l).symm (0,x))=_
  congr 1
  apply (gaps l).injective
  rw [AddEquiv.apply_symm_apply]
  simp [gaps];rfl

theorem tilt_pow (z : ℂ) (l : ℕ) (x : Q) :
    ket (tilted z) x^l=ket (tilted (z^l)) x := by
  unfold ket tilted;split_ifs <;> simp

theorem equal_raw (l : ℕ) (c z : ℂ) :
    agree l (Fidelity.power (Fin (l+1)) (c • ket (tilted z))) =
      c^(l+1) • ket (tilted (z^(l+1))) := by
  funext x
  simp only [agree_at,Fidelity.power,Pi.smul_apply,smul_eq_mul,prod_const,card_univ,
    Fintype.card_fin,mul_pow,tilt_pow]

theorem tilted_powers (l : ℕ) :
    agree l (Fidelity.power (Fin (l+1)) (phaseState ξ)) =
      normal3^l • phaseState (ξ^(l+1)) ∧
    mass (agree l (Fidelity.power (Fin (l+1)) (phaseState ξ)))=(1/3:ℝ)^l := by
  have u : U (ξ^(l+1)) := by rw [StrangeCubic.U,map_pow,← mul_pow,unitXi,one_pow]
  have a : agree l (Fidelity.power (Fin (l+1)) (phaseState ξ)) =
      normal3^l • phaseState (ξ^(l+1)) := by
    rw [phaseState,equal_raw,phaseState,pow_succ normal3,smul_smul]
  exact ⟨a,by rw [a,mass_scale,phase_unit u,mul_one,norm_pow,← pow_mul,mul_comm, pow_mul,normal3_sq]⟩

end

end Ternary
#print axioms Ternary.agree_branch
#print axioms Ternary.tilted_powers
