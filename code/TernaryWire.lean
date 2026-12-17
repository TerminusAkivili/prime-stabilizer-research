import TernaryMoment
import AbelOrbit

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

abbrev Q := W 1
abbrev L := V 1

def wire : F ≃+ Q where
  toFun x := fun _ => x
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := funext fun i => congrArg x (Subsingleton.elim 0 i)
  map_add' _ _ := rfl

def dir (q t : F) : L := (wire q,wire t)
def dx := dir 1 0
def dz := dir 0 1
def dy := dx+dz
def dw := dx+2 • dz

theorem wire_sum {M : Type} [AddCommMonoid M] (f : Q → M) :
    ∑ x,f x = f (wire 0)+(f (wire 1)+f (wire 2)) :=
  (wire.toEquiv.sum_comp f).symm.trans (sum3 _)

theorem dot_one (x y : F) : dot (wire x) (wire y)=x*y := by
  simp only [dot,Fin.sum_univ_one];rfl
theorem area_one (x y a b : F) : area (dir x y) (dir a b)=x*b-y*a := by
  simp only [dir,area,dot_one]

theorem area_xz : area dx dz=1 := by rw [dx,dz,area_one];simp

theorem line_onto (u : L) : ∃ x y,u=dir x y := by
  obtain ⟨⟨a,b⟩,e⟩ := (wire.prodCongr wire).surjective u
  exact ⟨a,b,e.symm⟩

theorem line_split (x y : F) : dir x y=x • dx+y • dz := by
  apply Prod.ext <;> funext i <;> simp [dx,dz,dir,wire]

theorem four_lines (u : L) (h : u≠0) : u=dx ∨ u= -dx ∨ u=dz ∨ u= -dz ∨
    u=dy ∨ u= -dy ∨ u=dw ∨ u= -dw := by
  obtain ⟨a,b,rfl⟩ := line_onto u
  rcases casesF a with rfl|rfl|rfl <;> rcases casesF b with rfl|rfl|rfl
  · exact (h rfl).elim
  all_goals decide +kernel

theorem four_ne : dx≠0 ∧ dz≠0 ∧ dy≠0 ∧ dw≠0 := by decide +kernel

def axisMap (T : Clifford Q Q) : L ≃+ L := ((lab 1).trans T.lab).trans (lab 1).symm

theorem axis_label (T : Clifford Q Q) (v : L) :
    lab 1 (axisMap T v)=T.lab (lab 1 v) := (lab 1).apply_symm_apply _

theorem axis_area (T : Clifford Q Q) (u v : L) :
    area (axisMap T u) (axisMap T v)=area u v := by
  have e := T.skew_map (lab 1 u) (lab 1 v)
  rw [← axis_label,← axis_label,skew_lab,skew_lab] at e
  exact neg_injective (ch_inj e)

def profile (g : Q → ℂ) (v : L) := visibility g (lab 1 v)
@[simp] theorem profile_neg (g : Q → ℂ) (v : L) : profile g (-v)=profile g v := by
  rw [profile,profile,map_neg,visibility_neg]
theorem profile_move (T : Clifford Q Q) (g : Q → ℂ) (v : L) :
    profile (T.map g) (axisMap T v)=profile g v := by
  rw [profile,profile,axis_label,visibility_move]

theorem profile_scale {c : ℂ} (nc : c≠0) (g : Q → ℂ) (v : L) :
    profile (c • g) v=profile g v := visibility_scale _ nc _

end

end Ternary
#print axioms Ternary.axis_area
#print axioms Ternary.profile_move
#print axioms Ternary.four_lines
