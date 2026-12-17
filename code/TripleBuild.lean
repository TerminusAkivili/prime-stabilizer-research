import TripleReduce
open scoped Classical
namespace ThreeSquares
variable {m : ℤ}

def Solved (d : ℕ) := ∃ x y z : ℤ,x^2+y^2+z^2=(d:ℤ)

/-- A positive n congruent to −1 modulo d, with −d a square modulo n,
gives an integral Gram form representing d. -/
theorem construct {d n : ℕ} (h : 0<d) (u : 0<n)
    (e : (d:ℤ) ∣ (n:ℤ)+1) (x : ℤ) (v : (n:ℤ) ∣ x^2+d) : Solved d := by
  obtain ⟨b,r⟩ := e
  obtain ⟨j,g⟩ := v
  let c : ℤ := d*b^2*j-n-2
  have y : (n:ℤ)*c-(d:ℤ)*(x*b)^2=1 := by
    have p : x^2=(n:ℤ)*j-d := by linarith
    unfold c
    rw [mul_pow,p]
    linear_combination ((d:ℤ)*b+n+1)*(-r)
  apply Form.three
  refine ⟨d,b,c,1,0,x*b,by exact_mod_cast h,?_,?_,1,0,0,by ring⟩
  · rw [← r];have l : (0:ℤ)<n := by exact_mod_cast u
    linarith
  · linear_combination y - c * r

end ThreeSquares
#print axioms ThreeSquares.construct
