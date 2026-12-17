import SynthGauss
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

theorem binary_entry (i j : ZMod 2) :
    butterfly 2 (point i) j=beta 2*χ (-(j*i)) := by
  have u : (univ:Finset (ZMod 2))={0,1} := by decide
  have h : -(1:ZMod 2)=1 := by decide
  have v : digitPhase 2 1=Complex.I := by change Complex.I^1=_;rw [pow_one]
  have z : digitPhase 2 0=1 := by change Complex.I^0=_;rw [pow_zero]
  rw [butterfly,mix_entry,beta,if_pos rfl,u,sum_insert (by decide : (0:ZMod 2)∉({1}:Finset _)),
    sum_singleton]
  rcases bits i with rfl|rfl <;> rcases bits j with rfl|rfl <;>
    simp [z,v,h,bit_sign] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem three_sum (v : ZMod 3) :
    ∑ k,digitPhase 3 k*χ (v*k)=χ (-(v^2))*(1+2*root 3) := by
  have u : (univ:Finset (ZMod 3))={0,1,2} := by decide
  have r : ∑ k : ZMod 3, χ (k^2) =1+2*root 3 := by
    rw [u,sum_insert (by decide : (0:ZMod 3)∉({1,2}:Finset _)),
      sum_insert (by decide : (1:ZMod 3)∉({2}:Finset _)),sum_singleton,
      show (2:ZMod 3)^2=1 by decide,zero_pow (by decide : 2≠0),one_pow,
      AddChar.map_zero_eq_one]
    change 1+(root 3+root 3)=_;ring
  rw [← r,mul_sum]
  apply Fintype.sum_equiv (Equiv.subRight v);intro k
  rw [digitPhase,if_neg (by decide : 3≠2),← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
  congr 1
  change k^2+v*k=-(v^2)+(k-v)^2
  have t : (3:ZMod 3)=0 := by decide
  linear_combination v*k*t

theorem three_entry (i j : ZMod 3) :
    butterfly 3 (point i) j=beta 3*χ (-(j*i)) := by
  rw [butterfly,mix_entry,three_sum,beta,if_neg (by decide : 3≠2)]
  have u : digitPhase 3 j * digitPhase 3 i * χ (-((j-i)^2))=χ (-(j*i)) := by
    simp only [digitPhase,show (3:ℕ)≠2 by decide,if_false,← AddChar.map_add_eq_mul]
    congr 1
    have t : (3:ZMod 3)=0 := by decide
    linear_combination j*i*t
  rw [← u];push_cast;ring

def SmallPrime (p : ℕ) := p=2 ∨ p=3

theorem b_entry (h : SmallPrime p) (i j : ZMod p) :
    butterfly p (point i) j=beta p*χ (-(j*i)) := by
  rcases h with rfl|rfl
  · exact binary_entry i j
  exact three_entry i j

theorem b_sum (h : SmallPrime p) (f : ZMod p → ℂ) (j : ZMod p) :
    butterfly p f j=beta p*∑ k,χ (-(j*k))*f k := by
  rw [entry_sum,mul_sum]
  exact sum_congr rfl fun k _ => by rw [matrix,b_entry h,mul_assoc]

end
end Synthesis
#print axioms Synthesis.b_entry
#print axioms Synthesis.b_sum
