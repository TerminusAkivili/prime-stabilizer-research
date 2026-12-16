/- Combining the finite menu, nonzero witness, safety and copy count. -/
import BranchSyntax
open PrimeFourier Chirp AffinePhase Finset SquareGraph DirectFilter

namespace Postselect
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {V : Type} [AddCommGroup V] [Module (ZMod p) V]

abbrev Plan (p : ℕ) (V : Type) :=
  Tests p V × (ZMod p) × {k : (ZMod p) → (ZMod p) // ∀ r, k r ≠ 0} × ((ZMod p) → (ZMod p) → (ZMod p))

abbrev Triple (p : ℕ) := (ZMod p) × (ZMod p) × (ZMod p)

def cubic (z : Triple p) := ZMod.stdAddChar (z.1*z.2.1*z.2.2)

def play (s : Plan p V) (f : V → ℂ) (z : Triple p) :=
  menu (project f s.1) s.2.1 s.2.2.1.val s.2.2.2 z.1 z.2.1 z.2.2

theorem number (s : Plan p V) : Branch p V (2*p^2*(p-2)) (play s) := by
  rcases s with ⟨i,b,⟨k,hk⟩,t⟩
  let E := (Triple p × (ZMod p)) × (ZMod p)
  let X (a : E) := a.1.1.1 + a.1.1.2.1
  let Y (a : E) := a.1.1.1 - a.1.1.2.1
  let P (a : E) := a.1.2
  let Q (a : E) := a.2
  let Z (a : E) := a.1.1.2.2
  let R (a : E) := (P a-Q a)/4
  have hX : Form X := by intro x y u; dsimp [X,E]; ring
  have hY : Form Y := by intro x y u; dsimp [Y,E]; ring
  have hP : Form P := by intro x y u; rfl
  have hQ : Form Q := by intro x y u; rfl
  have hZ : Form Z := by intro x y u; rfl
  have hR : Form R := by intro x y u; dsimp [R,P,Q,E]; ring
  have a := Branch.tensor (squared i b k t X P hX hP) (squared i b k t Y Q hY hQ)
  have m := Branch.contract _ (Branch.contract _ (Branch.phase Z R hZ hR a))
  rw [show 2*p^2*(p-2)=p*((p-2)*p)+p*((p-2)*p) by ring]
  unfold play menu output
  simpa only [X,Y,P,Q,Z,R,bin,mul_comm (ZMod.stdAddChar _)] using m

theorem exact_concentration (odd : p ≠ 2) [Finite V] :
    Finite (Plan p V) ∧
    (∀ s : Plan p V, Branch p V (2*p^2*(p-2)) (play s)) ∧
    (∀ (s : Plan p V) (f : V → ℂ), ∃ c : ℂ, ∀ z : Triple p, play s f z = c * cubic z) ∧
    (∀ f : V → ℂ, f ≠ 0 → ¬Stabilizer p f →
      ∃ (s : Plan p V) (c : ℂ), c ≠ 0 ∧ ∀ z : Triple p, play s f z = c * cubic z) := by
  refine ⟨inferInstance,number,?_,?_⟩
  · intro s f
    obtain ⟨c,e⟩ := correct_all_branches odd (project f s.1)
      s.2.1 s.2.2.1.val s.2.2.2 s.2.2.1.property
    exact ⟨c,fun z => e z.1 z.2.1 z.2.2⟩
  · intro f nz hm
    have two : (2:(ZMod p)) ≠ 0 := by
      have nz' : ((2:ℕ):(ZMod p)) ≠ 0 := fun h0 => odd
        ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
          ((ZMod.natCast_eq_zero_iff _ _).mp h0))
      simpa using nz'
    obtain ⟨i,hi⟩ := reduce_block two f nz hm
    obtain ⟨b,k,t,c,hk,hc,he⟩ := one_qudit_concentration odd (project f i) hi
    exact ⟨(i,b,⟨k,hk⟩,t),c,hc,fun z => he z.1 z.2.1 z.2.2⟩

end
end Postselect

#print axioms Postselect.exact_concentration

