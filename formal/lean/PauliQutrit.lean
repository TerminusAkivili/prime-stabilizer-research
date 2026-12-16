/- Both nontrivial qutrit commutation characters give a uniform
measurement and preserve the Gram matrix on the entire original code. -/
import PauliFrame
import StrangeFourier
namespace PauliQutrit
open PauliReplacement StrangePhase Complex
open scoped ComplexConjugate

theorem cyclic {w : ℂ} (hw : w = ω ∨ w = ω^2) :
    conj w * w = 1 ∧ (∀ i < 3, ∀ j < 3, w^i = w^j → i = j) := by
  have e : ω ≠ 1 := by
    intro h
    have q := quad
    rw [h] at q
    norm_num at q
  have f : ω^2 ≠ 1 := by
    intro h
    have u := cube
    rw [show 3 = 2+1 from rfl,pow_succ,h,one_mul] at u
    exact e u
  have a : ω ≠ 0 := by
    intro h
    have u := cube
    rw [h] at u
    norm_num at u
  have q : ω^2 ≠ ω := by
    intro h
    exact e (mul_left_cancel₀ a (by rwa [← pow_two,mul_one]))
  have t : (ω^2)^2 = ω := by
    rw [← pow_mul,show 2*2 = 3+1 from rfl,pow_succ,cube,one_mul]
  constructor
  · have h := StrangeFourier.unit
    rcases hw with rfl|rfl
    · exact (mul_comm _ _).trans h
    · rw [map_pow,← mul_pow,mul_comm,h,one_pow]
  · intro i hi j hj
    have x : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have y : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hw with rfl|rfl <;> rcases x with rfl|rfl|rfl <;> rcases y with rfl|rfl|rfl <;>
      simp [t,e,f,q,Ne.symm e,Ne.symm f,Ne.symm q]

theorem coin3 {ι : Type} [Fintype ι] {u v : Vec ι} {G M : Op ι} {z w : ℂ}
    (comm : ∀ x, G (M x) = w • M (G x)) (hu : G u = u) (hv : G v = v)
    (g : PauliReplacement.unitary G) (m : PauliReplacement.unitary M)
    (hw : w = ω ∨ w = ω^2) (hz : conj z*z = 1) :
    PauliReplacement.inner (outcome 3 z M u) (outcome 3 z M v) =
        PauliReplacement.inner u v / 3 := by
  simpa using replacement (by decide : 0 < 3) comm hu hv g m (cyclic hw).1 hz (cyclic hw).2

#print axioms coin3
end PauliQutrit
