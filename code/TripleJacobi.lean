import TripleBuild
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
open scoped Classical
namespace ThreeSquares
variable {m : ℤ}

variable {d m q : ℕ}

theorem square_mod (p : q.Prime) (h : jacobiSym (-(d:ℤ)) q=1) :
    ∃ x : ℤ,(q:ℤ) ∣ x^2+d := by
  letI := Fact.mk p
  obtain ⟨u,r⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  refine ⟨u.val,?_⟩
  have k : -(d:ℤ) ≡ (u.val:ℤ)^2 [ZMOD q] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_pow,Int.cast_natCast,ZMod.natCast_zmod_val,sq]
    exact r
  simpa only [sub_neg_eq_add] using Int.modEq_iff_dvd.mp k

theorem double_square {x : ℤ} (o : q%4=1) (h : (q:ℤ) ∣ x^2+d) :
    ∃ y : ℤ,2*(q:ℤ) ∣ y^2+d := by
  obtain ⟨t,u⟩ := h
  by_cases e : t%2=0
  · obtain ⟨a,r⟩ := Int.dvd_of_emod_eq_zero e
    exact ⟨x,a,by rw [u,r];ring⟩
  obtain ⟨a,r⟩ := Int.dvd_of_emod_eq_zero (show (t+2*x+q)%2=0 from by omega)
  exact ⟨x+q,a,by linear_combination u+(q:ℤ)*r⟩

theorem neg_mod {a : ℕ} (v : d ∣ a+1) : jacobiSym a d=jacobiSym (-1) d := by
  have h : (-1:ℤ) ≡ a [ZMOD d] := Int.modEq_iff_dvd.mpr (by
    rw [sub_neg_eq_add];exact_mod_cast v)
  exact (jacobiSym.mod_left' h).symm

theorem reduce_symbol (v : q%4=1) (o : Odd d) :
    jacobiSym (-(d:ℤ)) q=jacobiSym q d := by
  rw [← neg_one_mul, jacobiSym.mul_left,jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_one_mod_four v,one_mul,jacobiSym.quadratic_reciprocity_one_mod_four' o v]

theorem odd_one (h : d%4=1) (v : q%4=1) (u : d ∣ q+1) :
    jacobiSym (-(d:ℤ)) q=1 := by
  have o : Odd d := Nat.odd_iff.mpr (by omega)
  rw [reduce_symbol v o,neg_mod u,jacobiSym.at_neg_one o,ZMod.χ₄_nat_one_mod_four h]

theorem odd_three (h : d%8=3) (v : q%4=1) (u : d ∣ 2*q+1) :
    jacobiSym (-(d:ℤ)) q=1 := by
  have o : Odd d := Nat.odd_iff.mpr (by omega)
  rw [reduce_symbol v o]
  have t := neg_mod u
  rw [Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,jacobiSym.at_two o,
    ZMod.χ₈_nat_eq_if_mod_eight,h,jacobiSym.at_neg_one o,
    ZMod.χ₄_nat_three_mod_four (by omega : d%4=3)] at t
  simp [Nat.odd_iff.mp o] at t
  exact t

theorem even_symbol (o : Odd m) (v : q%4=1) (u : m ∣ q+1)
    (e : (m%4=1 ∧ q%8=1) ∨ (m%4=3 ∧ q%8=5)) :
    jacobiSym (-((2*m:ℕ):ℤ)) q=1 := by
  rw [Nat.cast_mul,Nat.cast_ofNat,← mul_neg,jacobiSym.mul_left,reduce_symbol v o,
    neg_mod u,jacobiSym.at_neg_one o,jacobiSym.at_two (Nat.odd_iff.mpr (by omega : q%2=1)),
    ZMod.χ₈_nat_eq_if_mod_eight]
  rcases e with ⟨a,b⟩|⟨a,b⟩
  · rw [ZMod.χ₄_nat_one_mod_four a,b];simp [show q%2=1 from by omega]
  · rw [ZMod.χ₄_nat_three_mod_four a,b];norm_num [show q%2=1 from by omega]

end ThreeSquares
#print axioms ThreeSquares.square_mod
#print axioms ThreeSquares.odd_one
#print axioms ThreeSquares.odd_three
#print axioms ThreeSquares.even_symbol
