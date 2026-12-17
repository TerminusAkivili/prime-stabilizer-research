import HepInput
import HepLabels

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

open SevenUniversal (signAt shiftBy eigen)
open SevenBits (cczSign)

def ccz (t : Out) := χ (t 0*t 1*t 2)

@[simp] theorem ccz_at (w : ℕ) : ccz (bin 3 w)=(cczSign w : ℂ) := by
  rw [cczSign,← chi_nat,Nat.cast_mul,Nat.cast_mul];rfl

theorem ccz_ne : ccz≠0 := fun k => (dne χ _) (congrFun k 0)
theorem ccz_mass : mass ccz=8 := by simp [ccz,mass,Out]

theorem three_num (t : Label Out) (h : t≠0) : ∃ q : ℕ,0<q ∧ q<64 ∧ tag 3 q=t := by
  obtain ⟨q,a,rfl⟩ := tags 3 t
  exact ⟨q,Nat.pos_of_ne_zero (by intro e;rw [e,tag_zero] at h;contradiction),a,rfl⟩

theorem three_ne (h : 0<a) (e : a<64) : tag 3 a≠0 := by
  rw [← tag_zero 3,ne_eq,tag_eq];norm_num;omega

theorem sign_at (h : a<64) (w : ℕ) :
    (tag 3 a).2 (bin 3 w)=(signAt a w:ℂ) := by
  have e : a/8<8 := by omega
  change χ (dot (bin 3 (a/8%8)) (bin 3 w))=_
  rw [Nat.mod_eq_of_lt e,flip,dot3 w e,chi_nat]
  rfl

theorem bin_move (q w : ℕ) :
    bin 3 (shiftBy q w)=bin 3 w+(tag 3 q).1 := bin_xor 3 w (q%8)

theorem move_bound (q : ℕ) (e : w<8) : shiftBy q w<8 :=
  Nat.xor_lt_two_pow (n:=3) e (Nat.mod_lt _ (by decide))

def coordinates (f : Out → ℂ) (w : ℕ) := f (bin 3 w)

theorem three_eigen {y : Out → ℂ} {v : Label Out} (n : v≠0) (k : v∈modes y) :
    eigen (coordinates y) := by
  obtain ⟨q,a,b,rfl⟩ := three_num v n
  obtain ⟨z,_,h⟩ := k
  let u := tag 3 q
  refine ⟨q,a.ne',b,(u.2 u.1)⁻¹*z,fun w _ => ?_⟩
  have t := congrFun h (bin 3 w+u.1)
  change u.2 (bin 3 w+u.1)*y (bin 3 w+u.1+u.1)=z*y (bin 3 w+u.1) at t
  rw [add_assoc,twice,add_zero,AddChar.map_add_eq_mul] at t
  rw [coordinates,coordinates,bin_move,← sign_at b]
  change u.2 _*y _ = _ * y _
  rw [mul_assoc,← t,mul_comm (u.2 (bin 3 w)) (u.2 u.1),mul_assoc (u.2 u.1),← mul_assoc,inv_mul_cancel₀ (dne _ _),one_mul]
  

theorem ccz_clear {v : Label Out} (h : v∈modes ccz) : v=0 := by
  by_contra n
  exact one_ne_zero (SevenUniversal.excludes 1 _ (fun _ _ => by simp [coordinates]) (three_eigen n h))

theorem ray_eigen {y : Out → ℂ} (h : Ray y) : eigen (coordinates y) := by
  by_cases p : ∃ v∈modes y,v≠0
  · obtain ⟨_,a,b⟩ := p;exact three_eigen b a
  push Not at p
  have z : tag 3 1∈perp (modes y) := by intro u hu;rw [p _ hu,skew_zero]
  exact three_eigen (three_ne (by decide) (by decide)) (h.2 z)

end

end Heptad
#print axioms Heptad.ccz_clear
#print axioms Heptad.ray_eigen
