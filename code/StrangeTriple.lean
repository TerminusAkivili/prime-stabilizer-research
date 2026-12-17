import SquareRate

/- A complete modular sum measurement on three translated Strange
states. The finite verification operates on integer amplitudes.
The two good records are corrected inside their readout maps. -/
open Finset RankTransfer RegisterPath ComplexConjugate Fidelity Postselect Real
open scoped Classical
namespace Qutrit
noncomputable section
local notation "F" => ZMod 3
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod 3) ℂ)
local notation "P" => (ZMod 3 × ZMod 3)
variable {δ : ℝ}

def sign (x : F) : ℤ := if x=0 then 0 else if x=1 then 1 else -1
def raw (x : F) : ℂ := sign x
def strange := normal (Fin 2) • raw

def undo (s : F) (z : P) : Fin 3 → F :=
  let r := if s=2 then 1 else s
  let a := ![r-z.2,2*z.2-z.1,z.1-z.2]
  fun j => if s=2 then 2-a j else 1+a j

def perm : F × P ≃ (Fin 3 → F) :=
  Equiv.ofBijective (fun z => undo z.1 z.2) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · exact (show ∀ x y : F × P, undo x.1 x.2=undo y.1 y.2 → x=y from by decide +kernel)
    · simp [ZMod.card])

def project (s : F) : Kernel (Fin 3 → F) P :=
  fun z => if z.1=undo s z.2 then 1 else 0

theorem projected (s : F) (f : (Fin 3 → F) → ℂ) (z : P) :
    act (project s) f z = f (undo s z) := by simp [act,project,ite_mul]

theorem sum_gate : Gate 3 project := by
  apply gate_of_complete
  · intro s
    apply Gauss.Form.delta
    · intro x y; simp
    intro x y
    funext j
    by_cases h : s=2 <;> fin_cases j <;> simp [undo,h] <;> ring
  intro f g
  rw [bracket,← Equiv.sum_comp perm]
  simp only [bracket,projected,Fintype.sum_prod_type]; rfl

theorem signs : ∀ (s : F), s≠0 → ∀ z : P,
    (∏ j : Fin 3, sign (undo s z j)) =
    (if s=1 then (-1:ℤ) else 1) * (if z.1^2=z.2 then 1 else 0) := by decide +kernel

theorem success {s : F} (hs : s≠0) :
    act (project s) (copies 3 raw) = (if s=1 then (-1:ℂ) else 1) • graph := by
  funext z
  rw [projected,Pi.smul_apply,smul_eq_mul,graph,copies]
  have e := congrArg (fun k : ℤ => (k:ℂ)) (signs s hs z)
  simpa [raw,apply_ite (fun k : ℤ => (k:ℂ))] using e

theorem raw_mass : mass raw=2 := by
  have e : (univ : Finset F) = {0,1,2} := by decide +kernel
  rw [mass,e]
  norm_num [sign,raw,show (2:F)≠0 by decide,show (2:F)≠1 by decide,show (1:F)≠2 by decide]

theorem strange_mass : mass strange=1 := by
  rw [strange,mass_scale,raw_mass]
  simpa using normal_sq (Fin 2)

theorem record_rate (δ : ℝ) (s : F) :
    Stable 3 δ (act (project s) (copies 3 raw))
      (mass (act (project s) (copies 3 raw)) -
        (if s=0 then 0 else 3*(1-exp (-δ/2)))) := by
  by_cases h : s=0
  · rw [if_pos h,sub_zero]; exact Stable.trivial _ _ _
  let c := if s=1 then (-1:ℂ) else 1
  have hc : ‖c‖=1 := by unfold c; split <;> simp
  rw [if_neg h,success h,mass_scale,graph_mass,hc]
  exact ((square_rate δ).scale c).mono (by rw [hc]; exact le_of_eq (by ring))

theorem triple_rate (δ : ℝ) :
    Stable 3 δ (copies 3 strange) (1/4 + 3/4*exp (-δ/2)) := by
  have t := sum_gate.stable (fun s => record_rate δ s)
  have e : (univ : Finset F) = {0,1,2} := by decide +kernel
  rw [sum_sub_distrib,sum_gate.conserves,mass_copies,raw_mass,e] at t
  have hs : copies 3 strange = normal (Fin 2)^3 • copies 3 raw := by
    funext x; simp [copies,strange,prod_mul_distrib]
  rw [hs]
  have h : ‖normal (Fin 2)‖^2=1/2 := by
    have he := normal_sq (Fin 2)
    simp only [Fintype.card_fin,Nat.cast_ofNat] at he
    linarith
  apply (t.scale _).mono
  rw [norm_pow,← pow_mul,mul_comm 3 2,pow_mul,h]
  norm_num [show (2:F)≠0 by decide,show (1:F)≠2 by decide]
  linarith

end
end Qutrit
#print axioms Qutrit.triple_rate
