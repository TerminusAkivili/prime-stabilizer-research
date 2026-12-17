import TernaryWire
import AbelNoLocks

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

open AbelPauli RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {k h : Fin r → V n} {s t : W r} {v x z : V n} {f g : W n → ℂ}
    {K : AddSubgroup (Label (W n))}

variable {y y' : Q → ℂ} {m : ℤ} {A : Op (W n) Q} {a : Good k} {p : L}

/-- The integer readout of a leaf. Rounding will disappear from the
physical correspondence by exact divisibility. -/
def grid (m : ℤ) (y : Q → ℂ) (p : L) := ⌊(m:ℝ)^2*profile y p⌋
def OnGrid (m : ℤ) (y : Q → ℂ) := ∀ p,(grid m y p:ℝ)=(m:ℝ)^2*profile y p
def tag (m : ℤ) (y : Q → ℂ) := measure (grid m y) m dx dz

structure Readout (a : Good k) (s : W r) (A : Op (W n) Q) : Prop where
  size : n=r+1
  live : Live A
  support : (sector a s).supports A
  group_eq : checks A=group k

namespace Readout
variable (w : Readout a s A)
include w

theorem present : A (strange n)≠0 ↔ 0<massIndex k s := by
  constructor
  · intro z
    apply mass_live a
    exact fun h => z ((w.support _).symm.trans (by rw [h,map_zero]))
  intro h z
  obtain ⟨d,hd,e⟩ := (sector a s).ratio w.support w.live w.group_eq
  have t := (sector a s).factor _ e (strange n)
  rw [(mass_zero _).mpr z] at t
  have j := (mul_eq_zero.mp t.symm).resolve_left hd.ne'
  have m := mass_code a s
  rw [j,mul_zero] at m
  exact (show (0:ℝ)<massIndex k s by exact_mod_cast h).ne' m

theorem lift (p : L) : ∃ u : V n,links A (lab n u) (lab 1 p) := by
  obtain ⟨v,h⟩ := w.live.to_any (by rw [w.group_eq];exact width a w.size) (lab 1 p)
  obtain ⟨u,rfl⟩ := (lab n).surjective v
  exact ⟨u,h⟩

theorem aligned (q : links A (lab n v) (lab 1 p)) : ∀ i,area (k i) v=0 :=
  perp_iff.mp (by rw [← w.group_eq]; exact q.in_source w.live)

theorem intensity (q : links A (lab n v) (lab 1 p)) (h : 0<massIndex k s) :
    (massIndex k s:ℝ)^2*profile (A (strange n)) p=(spec k s v:ℝ) := by
  have m := mass_code a s
  have e : mass ((sector a s).proj (strange n))≠0 := by
    intro z;rw [z,mul_zero] at m
    exact (show (0:ℝ)<massIndex k s by exact_mod_cast h).ne' m
  rw [profile,w.live.output w.support w.group_eq q,m,spec_cast,
    wave_bracket a s v (w.aligned q),disp_act,bracket_scale,Complex.normSq_eq_norm_sq]
  conv_rhs => rw [norm_mul,mul_pow,norm_mul (gauge v),mul_pow (‖gauge v‖),gauge_norm,one_mul]
  have t : ‖(2:ℂ)^n*3^r‖=2^n*3^r := by norm_num [norm_mul,norm_pow]
  rw [t,mul_pow,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ e)]

theorem integer (q : links A (lab n v) (lab 1 p)) (h : 0<massIndex k s) :
    grid (massIndex k s) (A (strange n)) p=spec k s v := by
  rw [grid,w.intensity q h,Int.floor_intCast]

theorem exact_grid (h : 0<massIndex k s) : OnGrid (massIndex k s) (A (strange n)) := by
  intro p
  obtain ⟨v,q⟩ := w.lift p
  rw [w.integer q h,w.intensity q h]
end Readout

end

end Ternary
#print axioms Ternary.Readout.exact_grid
#print axioms Ternary.Readout.present
