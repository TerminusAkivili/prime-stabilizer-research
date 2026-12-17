import RealEigen
import SynthLocalize
import SynthSkew
import SynthAdmissible
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace RealLift
variable {I J : Type} [Fintype I] [Fintype J] {v : I → L} {M : Matrix I I ℝ}

def RealEntry (p : ℕ) (L : Subfield ℂ) (z : ℂ) := z∈L ∧ conj z=z ∧ IsIntegral (D p) z

theorem integral_ring (h : z∈ringP p) : IsIntegral (D p) z :=
  integral_down (isIntegral_algebraMap (R:=ringP p) (A:=ℂ) (x:=⟨_,h⟩))

theorem parts (k : Kron L) (r : K p≤L) (e : z∈L) (h : IsIntegral (D p) z) :
    ∃ a b, RealEntry p L a ∧ RealEntry p L b ∧ z=a+root p*b := by
  let b := (z-conj z)*(skew p)⁻¹
  have m : b∈L := L.mul_mem (L.sub_mem e (k.star e)) (r (sub_K (skew_inv p)))
  have v : IsIntegral (D p) b := (h.sub (integral_conj h)).mul (integral_ring (skew_inv p))
  have q : conj b=b := by
    unfold b
    rw [map_mul,map_sub,map_inv₀,skew_bar,starRingEnd_self_apply,inv_neg,← neg_sub,neg_mul_neg]
  refine ⟨z-root p*b,b,⟨L.sub_mem e (L.mul_mem (r (root_K p)) m),?_,
    h.sub ((integral_ring (root_R p)).mul v)⟩,⟨m,q,v⟩,by ring⟩
  have c : (root p-conj (root p))*b=z-conj z := by
    change skew p*b=_
    rw [show b=(z-conj z)*(skew p)⁻¹ from rfl,mul_left_comm,
      mul_inv_cancel₀ (skew_ne p),mul_one]
  rw [map_sub,map_mul,q]
  linear_combination c

omit [Fintype I] in
theorem split {g : I → ℂ} (h : Admissible p g) :
    ∃ (L : Subfield ℂ) (t : I×Bool → ℂ),Kron L ∧ (∀ j, RealEntry p L (t j)) ∧
      ∀ i, g i=t (i,false)+root p*t (i,true) := by
  obtain ⟨L,k,r,e⟩ := (common_iff (p:=p)).mpr h.1
  choose a b u v m using fun i => parts k r (e i) (h.2 i)
  refine ⟨L,fun i => if i.2 then b i.1 else a i.1,k,?_,m⟩
  rintro ⟨i,_|_⟩
  · exact u i
  · exact v i

end RealLift

end
end Synthesis
#print axioms Synthesis.RealLift.parts
#print axioms Synthesis.RealLift.split
