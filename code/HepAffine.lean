import HepChart
import SevenSliceAudit
import AbelDiagonal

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

def affine8 (l : Labels) := oct.all fun i => oct.all fun j =>
  l[i ^^^ j]! == (l[i]! ^^^ l[j]! ^^^ l[0]!)

def curvature (q : ℕ → ℕ) (i j : ℕ) := q (i ^^^ j)+ (4-q i%4)+(4-q j%4)

def lawful8 (δ : Decoder) := affine8 δ.slice && affine8 δ.move &&
  (phaseGate δ 0 % 4 == 0) &&
  (oct.all fun i => oct.all fun j => oct.all fun k =>
    let v := curvature (phaseGate δ) i
    v (j ^^^ k)%4 == (v j+v k)%4)

def at8 (n : ℕ) (l : Labels) (i : Out) := bin n l[num i]!

theorem affine8_def (h : affine8 l=true) (x y : Out) :
    at8 n l (x+y)=at8 n l x+at8 n l y+at8 n l 0 := by
  simp only [affine8,oct,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  have z : num (0:Out)=0 := by rw [← bin_zero 3,num_bin (by decide)]
  rw [at8,at8,at8,at8,num_add,z,h _ (num_lt x) _ (num_lt y),bin_xor,bin_xor]

def flat8 (n : ℕ) (h : affine8 l=true) : Out →+ Space n where
  toFun i := at8 n l i+at8 n l 0
  map_zero' := twice _
  map_add' x y := by rw [affine8_def h];abel

theorem flat8_eq (n : ℕ) (h : affine8 l=true) (v : Out) :
    at8 n l 0+flat8 n h v=at8 n l v := by
  change at8 n l 0+(at8 n l v+at8 n l 0)=_
  rw [add_left_comm,twice,add_zero]

def fetch (l : Labels) : Op Reg Out where
  toFun f i := f (at8 7 l i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fetch_safe (h : affine8 l=true) : Safe (fetch l) := by
  have e : fetch l=pull (flat8 7 h) (at8 7 l 0) := by
    apply LinearMap.ext;intro f;funext i
    simp only [pull,fetch,LinearMap.coe_mk,AddHom.coe_mk,flat8_eq]
  rw [e];exact pull_safe _ _

def send8 (l : Labels) : Op Out Out :=
  kernel fun t => if t.2=at8 3 l t.1 then 1 else 0

theorem send8_safe (h : affine8 l=true) : Safe (send8 l) := by
  have e : send8 l=push (flat8 3 h) (at8 3 l 0) := by
    simp only [send8,push,flat8_eq]
  rw [e];exact push_safe _ _

end

end Heptad
#print axioms Heptad.fetch_safe
#print axioms Heptad.send8_safe
