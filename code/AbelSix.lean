import AbelQubit
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Postselect
namespace Six
abbrev B := Bit
abbrev F := (B × B) × Triple 2
local notation "χ" => (ZMod.stdAddChar : Dual Bit)

def bits6 : F →+ (Fin 6 → B) where
  toFun t :=
    let r := t.1.1
    let s := t.1.2
    let u := t.2.2.1
    let v := t.2.2.2
    ![r+s,u+r+s,v+r+s,r+u+v+s,s,s]
  map_zero' := by funext i; fin_cases i <;> simp
  map_add' x y := by funext i; fin_cases i <;> simp <;> abel

def offset6 : Fin 6 → B := ![0,0,0,1,0,0]

def sign (t : F) := χ (t.2.1*t.1.1+t.1.2)

theorem phase : Ray sign := by
  let L (t : F) : F →+ B := {
    toFun v := t.2.1*v.1.1+v.2.1*t.1.1
    map_zero' := by simp
    map_add' x y := by simp [mul_add,add_mul];ring }
  exact quad_ray χ (fun t : F => t.2.1*t.1.1+t.1.2) L (fun x y => by simp [L];ring)

def branch : Op (Fin 6 → B) (Triple 2) :=
  (sumFirst (B × B) _).comp ((diag sign).comp (pull bits6 offset6))

theorem safe : Safe branch :=
  (safe_sum _ _).comp ((safe_diag phase).comp (pull_safe _ _))

theorem formula (f : B → ℂ) (x : Triple 2) :
    branch (copies 6 f) x=(f 0^5*f 1-f 0*f 1^5)*cubic x := by
  rcases x with ⟨x,y,z⟩
  change (∑ t : B × B, sign (t,x,y,z) * copies 6 f (offset6+bits6 (t,x,y,z))) = _
  rw [Fintype.sum_prod_type]
  have u : (univ:Finset B)={0,1} := by decide
  have h : (1:B)+1=0 := by decide
  simp only [u,sum_insert (by decide : (0:B)∉({1}:Finset B)),sum_singleton,copies,
    Fin.prod_univ_succ,Fin.prod_univ_zero,Pi.add_apply]
  rcases bits x with rfl|rfl <;> rcases bits y with rfl|rfl <;> rcases bits z with rfl|rfl <;>
    simp [bits6,offset6,sign,cubic,h,bit_sign] <;> ring

end Six

theorem qubit_filter {v : Bit → ℂ} (hn : v≠0) (nr : ¬Ray v) :
    ∃ A, FilterAt 2 (unitsNeeded 2) A ∧ A (copies (unitsNeeded 2) v) ≠0 := by
  rw [unitsNeeded,if_pos rfl]
  refine ⟨Six.branch,⟨Six.safe,fun f => rescale_cube (Six.formula f)⟩,?_⟩
  intro z
  exact mul_ne_zero ((bit_magic hn).mp nr) (dne _ _)
    ((Six.formula v 0).symm.trans (congrFun z 0))

theorem prime_filter (p : ℕ) [Fact p.Prime] {v : ZMod p → ℂ} (hn : v≠0) (nr : ¬Ray v) :
    ∃ A, FilterAt p (unitsNeeded p) A ∧ A (copies (unitsNeeded p) v) ≠0 := by
  by_cases h : p=2
  · subst p;exact qubit_filter hn nr
  exact odd_filter h hn nr

end
end AbelPauli
#print axioms AbelPauli.Six.formula
#print axioms AbelPauli.prime_filter
