import TripleJacobi
open scoped Classical
namespace ThreeSquares
variable {m : ℤ}

def Primes := ∀ (a b : ℕ), b≠0 → a.Coprime b → ∃ q, q.Prime ∧ q ≡ a [MOD b]

variable {m q a j : ℕ}

theorem prime (p : Primes) (h : 0<m) (t : Odd a) (u : m ∣ j*a+1) :
    ∃ q,q.Prime ∧ q%8=a%8 ∧ m ∣ j*q+1 := by
  have c : a.Coprime m := by
    refine Nat.coprime_of_dvd' fun k _ ka km =>
      (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right ka j)).mpr (km.trans u)
  have b : a.Coprime 8 := (Nat.coprime_two_right.mpr t).pow_right 3
  obtain ⟨q,r,v⟩ := p a (8*m) (by positivity) (b.mul_right c)
  exact ⟨q,r,v.of_dvd (dvd_mul_right _ _),
    (((v.mul_left j).add_right 1).dvd_iff (dvd_mul_left _ _)).mpr u⟩

theorem square_odd (o : Odd m) : m^2%8=1 := by
  have k := Deterministic.residue (m:ℤ)
  rw [Nat.odd_iff] at o
  have b : (m:ℤ)^2%8=1 := by omega
  exact_mod_cast b

theorem first (p : Primes) (o : Odd m) {r : ℕ} (t : r=1 ∨ r=5) :
    ∃ q,q.Prime ∧ q%8=r ∧ m ∣ q+1 := by
  have h : 0<m := Nat.pos_of_ne_zero (by have := Nat.odd_iff.mp o;omega)
  let a := (r+1)*m^2-1
  have g : a+1=(r+1)*m^2 := Nat.sub_add_cancel (show 0<(r+1)*m^2 from by positivity)
  have k : a%8=r := by
    have s := congrArg (· % 8) g
    dsimp only at s
    rw [Nat.mul_mod,square_odd o] at s
    rcases t with rfl|rfl <;> norm_num at s <;> omega
  have e : m ∣ 1*a+1 := by
    rw [one_mul,g];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _
  obtain ⟨q,r₁,r₂,r₃⟩ := prime p h (Nat.odd_iff.mpr (by omega : a%2=1)) e
  rw [one_mul] at r₃
  exact ⟨q,r₁,r₂.trans k,r₃⟩

theorem second (p : Primes) (h : m%8=3) :
    ∃ q,q.Prime ∧ q%4=1 ∧ m ∣ 2*q+1 := by
  have d : m ∣ 2*(m/2)+1 := by rw [show 2*(m/2)+1=m from by omega]
  obtain ⟨q,r,s,t⟩ := prime p (by omega : 0<m) (Nat.odd_iff.mpr (by omega)) d
  exact ⟨q,r,by omega,t⟩

end ThreeSquares
#print axioms ThreeSquares.prime
#print axioms ThreeSquares.first
#print axioms ThreeSquares.second
