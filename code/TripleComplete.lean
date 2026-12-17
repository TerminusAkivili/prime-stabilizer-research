import TripleProgression
import Mathlib.NumberTheory.LSeries.PrimesInAP
open scoped Classical
namespace ThreeSquares
variable {m : ℤ}

variable {d m : ℕ}

theorem dirichlet : Primes := by
  intro a b e h
  obtain ⟨q,_,p,v⟩ := Nat.forall_exists_prime_gt_and_modEq 0 e h
  exact ⟨q,p,v⟩

theorem one_case (h : d%4=1) : Solved d := by
  obtain ⟨q,p,v,u⟩ := first dirichlet (Nat.odd_iff.mpr (by omega : d%2=1)) (r:=1) (.inl rfl)
  obtain ⟨x,k⟩ := square_mod p (odd_one h (by omega) u)
  exact construct (by omega) p.pos (by exact_mod_cast u) x k

theorem three_case (h : d%8=3) : Solved d := by
  obtain ⟨q,p,v,u⟩ := second dirichlet h
  obtain ⟨x,k⟩ := square_mod p (odd_three h v u)
  obtain ⟨y,l⟩ := double_square v k
  exact construct (n:=2*q) (by omega) (by omega) (by exact_mod_cast u) y (by simpa using l)

theorem even_case (o : Odd m) : Solved (2*m) := by
  have v := Nat.odd_iff.mp o
  obtain ⟨q,p,t,u⟩ := first dirichlet o (r:=if m%4=1 then 1 else 5) (by split <;> simp)
  have h : q%4=1 := by split at t <;> omega
  have g : 2*m ∣ q+1 := (Nat.coprime_two_left.mpr o).mul_dvd_of_dvd_of_dvd (by omega) u
  obtain ⟨x,k⟩ := square_mod p (even_symbol o h u (by split at t <;> omega))
  exact construct (by omega) p.pos (by exact_mod_cast g) x k

/-- The three-square theorem in the residue classes needed here. -/
theorem represent (h : ¬4∣d) (b : d%8≠7) : Solved d := by
  by_cases t : d%2=0
  · obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero t
    exact even_case (Nat.odd_iff.mpr (by omega))
  by_cases u : d%4=1
  · exact one_case u
  exact three_case (by omega)

theorem squarefree (h : Squarefree d) (b : d%8≠7) :
    ∃ x y z : ℤ,x^2+y^2+z^2=(d:ℤ) :=
  represent (Nat.squarefree_iff_prime_squarefree.mp h 2 Nat.prime_two) b

end ThreeSquares
#print axioms ThreeSquares.dirichlet
#print axioms ThreeSquares.represent
#print axioms ThreeSquares.squarefree
