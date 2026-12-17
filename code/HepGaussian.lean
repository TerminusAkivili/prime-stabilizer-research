import HepAffine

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
open SevenSlices (Decoder GI rot atPhase phaseGate oct out)
open Complex (I)
variable {δ : Decoder}

def gauss (w : GI) : ℂ := w.1 + I*w.2

@[simp] theorem gaussian_zero : gauss (0,0)=0 := by simp [gauss]

theorem gaussian_ne {u : GI} (e : u≠(0,0)) : gauss u≠0 := by
  rintro k
  apply e
  exact Prod.ext (by simpa [gauss] using congrArg Complex.re k)
    (by simpa [gauss] using congrArg Complex.im k)

theorem gaussian_add (u v : GI) : gauss (SevenSlices.add u v)=gauss u+gauss v := by
  simp [gauss,SevenSlices.add];ring

theorem gaussian_rot (q : ℕ) (u : GI) : gauss (rot q u)=I^q*gauss u := by
  rw [← SevenAction.fourth,SevenMatrix.unit,rot]
  have h : q%4<4 := Nat.mod_lt _ (by decide)
  interval_cases r : q%4 <;> apply Complex.ext <;> norm_num [gauss,pow_succ]

theorem int_column (l : Labels) (w j : ℕ) :
    gauss (SevenSlices.column l w j)=(l.map fun a => obs a (D j) (bin 7 w)).sum := by
  induction l with
  | nil => exact gaussian_zero
  | cons a l ih =>
    simp only [SevenSlices.column,List.foldr_cons,List.map_cons,List.sum_cons] at ih ⊢
    rw [obs_dst,D,count7]
    have e : atPhase a (w ^^^ sh a)=SevenAction.power a (w ^^^ sh a) := by
      rw [atPhase,Nat.and_comm];rfl
    simp only [beq_iff_eq,sh] at *
    split
    · rw [gaussian_add,gaussian_rot,e,ih]
      simp [gauss]
    · rw [ih,mul_zero,zero_add]

theorem Fits.column (p : Fits s l) (h : Terminal s) (w j : ℕ) :
    gauss (SevenSlices.column l w j)=(16:ℂ)*s.proj (D j) (bin 7 w) := by
  rw [int_column,p.read,h];norm_num

end

end Heptad
#print axioms Heptad.gaussian_ne
#print axioms Heptad.gaussian_rot
#print axioms Heptad.Fits.column
