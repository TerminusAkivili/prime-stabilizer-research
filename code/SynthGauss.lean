import SynthAddress
import SynthColumns
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
    [AddCommGroup Z] [Fintype Z] {f g : X → ℂ} {A : Op X Y} {B : Op Y Z}
    {u : Label X}
open Postselect (Triple cubic)
open RegisterPath (normal normal_sq normal_ne)
open Planar (cubicUnit unit_cubic)
variable {s : Bench p} {I J : Type} [Fintype I] [Fintype J]
    {F : s.Θ → I → Op X Y} {G : s.Θ → J → Op Y Z}

local notation "χ" => ZMod.stdAddChar

theorem mix_entry (d : ZMod p → ℂ) (i j : ZMod p) :
    mixing (fourier p) d (point i) j = d j*d i*(p:ℂ)⁻¹ *
      ∑ k,d k*χ ((j-i)*k) := by
  let T := fourier p
  have u (k) : T.symm.map.toLinearMap (point i) k =
      normal (ZMod p) * conj (χ (i*k)) := by
    rw [← adj_turn]
    change bracket (T.map.toLinearMap (point k)) (point i)=_
    rw [last_point,fourier_point,map_mul]
    simp only [normal,Complex.conj_ofReal]
  have a : normal (ZMod p)*normal (ZMod p)=(p:ℂ)⁻¹ := by
    rw [← sq,normal,← Complex.ofReal_pow,inv_pow,Real.sq_sqrt (by positivity),ZMod.card,
      Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [mixing,LinearMap.comp_apply,LinearMap.comp_apply,diag_point,map_smul,map_smul]
  change d i • (d j * T.map.toLinearMap (diag d (T.symm.map.toLinearMap (point i))) j)=_
  rw [smul_eq_mul,entry_sum,mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl;intro k _
  change d i*(d j*(T.map.toLinearMap (point k) j*
    (d k*T.symm.map.toLinearMap (point i) k)))=_
  rw [u,fourier_point,sub_mul,← phase_diff,← a];ring

def digitPhase (p : ℕ) [Fact p.Prime] (x : ZMod p) : ℂ :=
  if p=2 then Complex.I^x.val else χ (x^2)

theorem digit_period (x : ZMod p) : digitPhase p x ^ period p=1 := by
  by_cases e : p=2
  · subst p;rw [digitPhase,if_pos rfl,← pow_mul,mul_comm,pow_mul]
    change (root 2 ^ period 2)^_=_
    rw [(primitive 2).pow_eq_one,one_pow]
  rw [digitPhase,if_neg e,period,if_neg e]
  exact char_root (field_site p) _ _

def butterfly (p : ℕ) [Fact p.Prime] := mixing (fourier p) (digitPhase p)
def beta (p : ℕ) [Fact p.Prime] :=
  if p=2 then (1+Complex.I)/2 else (1+2*root p)/3

theorem ternary_cube : root 3 ^ 3=1 := (primitive 3).pow_eq_one

theorem ternary_relation : root 3 ^2+root 3+1=0 := by
  have h := (primitive 3).geom_sum_eq_zero (period_gt 3)
  change ∑ i∈range 3,root 3^i=0 at h
  simp [sum_range_succ] at h
  linear_combination h

theorem ternary_star : conj (root 3)=root 3^2 := by
  rw [root_dagger]
  apply inv_eq_of_mul_eq_one_left
  rw [← pow_succ,ternary_cube]

end
end Synthesis
#print axioms Synthesis.mix_entry
#print axioms Synthesis.ternary_relation
#print axioms Synthesis.ternary_star
