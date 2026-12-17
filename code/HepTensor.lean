import HepDecoder

namespace Heptad
open Finset RankTransfer ComplexConjugate AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open SevenBits (bit wt pm)
open SevenFlags (Labels phase)
open scoped Classical BigOperators
noncomputable section
variable {n i j a b c d r u v w : ℕ}
variable {x y : ℂ} {ψ : Inp} {f g : Reg → ℂ} {s t : Code Reg}
   {A : Op Reg Out} {l m : Labels}

open SevenTensor (seed site tensor)
open SevenProjection (signedKet projection)
open SevenFlags (clock)
open Complex (I)

theorem next_bit (a j : ℕ) : bit a (j+1)=bit (a/2) j := by
  rw [bit,bit,pow_succ',Nat.div_div_eq_div_mul]

theorem tensor_terms (a : ℕ) (b : Bool) (n x z w : ℕ) :
    tensor a b n x z w=∏ i : Fin n,site a b (bit x i.val) (bit z i.val) (bit w i.val) := by
  induction n generalizing x z w with
  | zero => simp [tensor]
  | succ n ih =>
    rw [tensor,Fin.prod_univ_succ,ih]
    simp only [Fin.val_succ,next_bit,Fin.val_zero,show ∀ x,bit x 0=x%2 by simp [bit]]

theorem bit_weight (a b : ℕ) :
    (∑ i : Fin 7,bit a i.val * bit b i.val)=wt (a &&& b) := by
  rw [← count7]
  simp only [count,bin_val,SevenSites.bit_and]

def eigenstate (a : ℕ) (b : Bool) : Inp := fun i => seed a b i.val

theorem tensor_at (a : ℕ) (b : Bool) (x z w : ℕ) :
    tensor a b 7 x z w =
    I^wt (x &&& z)*(-1:ℂ)^wt (z &&& (w ^^^ x))*copies 7 (eigenstate a b) (bin 7 (w ^^^ x)) := by
  rw [tensor_terms]
  simp only [site,← SevenProduct.bit_xor,prod_mul_distrib,prod_pow_eq_pow_sum,bit_weight]
  simp only [copies,eigenstate,bin_val]

theorem signed_at (a : ℕ) (b : Bool) (g w : ℕ) :
    signedKet a b g w=obs g (copies 7 (eigenstate a b)) (bin 7 w) := by
  have e (i : ℕ) : (pm i:ℂ)=(-1:ℂ)^i := by rw [← chi_nat,chi_pow,pow_mul,Complex.I_sq]
  rw [signedKet,tensor_at,e,obs_dst,SevenAction.power,phase,pow_add,pow_add,
    pow_mul,pow_mul,Complex.I_sq,Nat.and_comm (clock g) _]
  unfold sh;ring

theorem projection_at (p : Fits s l) (a : ℕ) (b : Bool) (w : ℕ) :
    projection a b l w=Fintype.card s.group*s.proj (copies 7 (eigenstate a b)) (bin 7 w) := by
  simp only [projection,signed_at,p.read]

theorem Fits.six (p : Fits s l) (d : ExactDecoder s A) : SevenNecessary.decodes l (coeffs A) := by
  intro a _ b
  have e : Fintype.card s.group=16 := terminal_iff.mpr d.size
  have h : input (seed a b 0) (seed a b 1)=copies 7 (eigenstate a b) :=
    input_of (eigenstate a b)
  rw [mass_coeffs,h,d.mass,mass,wire_sum,mul_sum]
  apply sum_congr rfl
  intro w _
  rw [projection_at p,e,map_mul,Complex.normSq_eq_norm_sq (s.proj _ _)]
  norm_num

end

end Heptad
#print axioms Heptad.signed_at
#print axioms Heptad.Fits.six
