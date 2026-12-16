/- Decoding on a three-point orbit. Prove both the character and the
Parseval normalization. Coefficients and labels follow the manuscript. -/
import StrangeComplex
namespace StrangeFourier
open StrangePhase StrangeComplex Complex
open scoped ComplexConjugate
noncomputable section

def dft (v : Vec) : Vec := fun s => sum3 fun t => ω^(2*s*t) * v t
def chirp (c e : ℕ) (v : Vec) : Vec := fun t => ω^(2*c*t+e*t*t)*v t
def readout (c e s : ℕ) (v : Vec) := sum3 fun t => ω^(2*(s+c)*t+e*t*t) * v t
def displacement (c e : ℕ) (v : Vec) : Vec :=
  fun t => ω^(c+2*e+((t+2)%3)*e) * v ((t+2)%3)

theorem unit : ω*conj ω = 1 := by
  rw [bar]
  linear_combination -quad

theorem mag : normSq ω = 1 := by
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj, unit, ofReal_one]

theorem sq_bar : ω^2 = conj ω := by rw [bar]; linear_combination quad
theorem ortho : ω^2 + (conj ω)^2 + 1 = 0 := by
  rw [bar]
  linear_combination 2*quad

theorem pow_eq {x y : ℕ} (h : x%3 = y%3) : ω^x = ω^y := by
  rw [pow_reduced x,pow_reduced y,h]

theorem d0 (v : Vec) : dft v 0 = v 0 + (v 1 + v 2) := by
  simp [dft,sum3]

theorem d1 (v : Vec) : dft v 1 = v 0 + (conj ω*v 1 + ω*v 2) := by
  norm_num [dft,sum3]
  rw [show ω^4 = ω by rw [show 4 = 3+1 from rfl,pow_succ,cube,one_mul],sq_bar]

theorem d2 (v : Vec) : dft v 2 = v 0 + (ω*v 1 + conj ω*v 2) := by
  norm_num [dft,sum3]
  rw [show ω^8 = ω^2 from pow_eq (by decide),sq_bar,
      show ω^4 = ω by rw [show 4 = 3+1 from rfl,pow_succ,cube,one_mul]]

theorem sum_identity (x y z a b c : ℂ) :
    (a+b+c)*(x+y+z) + (a+ω*b+conj ω*c)*(x+conj ω*y+ω*z) +
     (a+conj ω*b+ω*c)*(x+ω*y+conj ω*z) = 3*(a*x+b*y+c*z) := by
  have t : ω+conj ω+1 = 0 := by rw [bar]; ring
  linear_combination (a*y+a*z+b*x+c*x)*t + (2*b*y+2*c*z)*unit + (b*z+c*y)*ortho

theorem parseval (v : Vec) : energy (dft v) = 3*energy v := by
  apply Complex.ofReal_injective
  simp only [energy,d0,d1,d2,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.normSq_eq_conj_mul_self,map_add,map_mul,starRingEnd_self_apply,← add_assoc]
  exact sum_identity _ _ _ _ _ _

theorem dft_reduced (v : Vec) (s : ℕ) : dft v s = dft v (s%3) := by
  have a : ω^(2*s*1) = ω^(2*(s%3)*1) := pow_eq (by omega)
  have b : ω^(2*s*2) = ω^(2*(s%3)*2) := pow_eq (by omega)
  simp only [dft,sum3,Nat.mul_zero,a,b]

/-- Two inverse Fourier sums in a pure clock update give one sample. -/
theorem clock (v : Vec) (s : ℕ) : dft (dft v) s = 3 * v ((2*s)%3) := by
  rw [dft_reduced, Nat.mul_mod 2 s 3]
  have t : ω+conj ω+1 = 0 := by rw [bar]; ring
  have u : s%3 = 0 ∨ s%3 = 1 ∨ s%3 = 2 := by omega
  rcases u with h|h|h
  · rw [h,d0,d0,d1,d2]
    norm_num
    linear_combination (v 1+v 2)*t
  · rw [h,d1,d0,d1,d2]
    norm_num
    linear_combination v 0*t + v 1*ortho + 2*v 2*unit
  · rw [h,d2,d0,d1,d2]
    norm_num
    linear_combination v 0*t + 2*v 1*unit + v 2*ortho

theorem factor (c e s : ℕ) (v : Vec) :
    readout c e s v = dft (chirp c e v) s := by
  unfold readout dft
  congr 1
  funext t
  rw [chirp,← mul_assoc,← pow_add]
  congr 2
  ring

theorem conservation (c e : ℕ) (v : Vec) :
    energy (fun s => readout c e s v) = 3*energy v := by
  rw [show (fun s => readout c e s v) = dft (chirp c e v) from funext fun s => factor c e s v,
    parseval]
  simp only [energy,chirp,map_mul,map_pow,mag,one_pow,one_mul]

/-- The measured row is a left eigenvector with the announced eigenvalue. -/
theorem eigen (c e s : ℕ) (v : Vec) :
    readout c e s (displacement c e v) = ω^(2*s) * readout c e s v := by
  have h0 : ω^(c+2*e+2*e) = ω^(2*s+(2*(s+c)*2+e*2*2)) := pow_eq (by omega)
  have h1 : ω^(2*(s+c)+e+(c+2*e)) = ω^(2*s) := pow_eq (by omega)
  have h2 : ω^(2*(s+c)*2+e*2*2+(c+2*e+e)) = ω^(2*s+(2*(s+c)+e)) := pow_eq (by omega)
  norm_num [readout,sum3,displacement]
  simp only [mul_add,← mul_assoc,← pow_add] at *
  ring_nf at *
  linear_combination v 2 * h0 + v 0 * h1 + v 1 * h2

#print axioms eigen
#print axioms conservation
#print axioms clock
end
end StrangeFourier
