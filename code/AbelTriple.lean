import AbelReader
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

namespace Tri
variable {p n b : ℕ} (s : X →+ Y) (i j : Y)

def one : Fin 3 → Y := ![i,i,j]
def two : Fin 3 → Y := ![i,j,i]
def three : Fin 3 → Y := ![j,i,i]
def last := one i j+two i j-three i j
def span := AddSubgroup.zmultiples (two i j-one i j) ⊔
  AddSubgroup.zmultiples (three i j-one i j)
def total (Y : Type) [AddCommGroup Y] : (Fin 3 → Y) →+ Y where
  toFun x := x 0+x 1+x 2
  map_zero' := by simp
  map_add' x y := by simp;abel

abbrev S := blocks (Fin 3) s
abbrev A := factorMap (S s) (span i j)
abbrev sumMap := (total Y).comp (S s)

omit [Fintype Y] in
theorem total_one : total Y (one i j)=i+i+j := rfl

omit [Fintype Y] in
theorem last_eq : last i j=![i+i-j,j,j] := by
  funext x;fin_cases x <;> simp [last,one,two,three]

theorem span_small (hp : 0<p) (t : ∀ y : Y,p • y=0) : Fintype.card (span i j) ≤ p^2 := by
  have e (v : Fin 3 → Y) : p • v = 0 := funext (fun l => t (v l))
  rw [sq]
  exact (join_upper _ _).trans (Nat.mul_le_mul (single_upper hp (e _)) (single_upper hp (e _)))

omit [Fintype X] [Fintype Y] in
theorem refine_sum : (A s i j).ker ≤ (sumMap s).ker := by
  intro x h
  have q : span i j ≤ (total Y).ker := by
    rw [span,sup_le_iff,AddSubgroup.zmultiples_le,AddSubgroup.zmultiples_le]
    simp [AddMonoidHom.mem_ker,total,one,two,three]
  exact q ((factor_ker _ _ _).mp h)

omit [Fintype Y] in
theorem generators :
    two i j-one i j∈span i j ∧ three i j-one i j∈span i j ∧ last i j-one i j∈span i j := by
  have a : two i j-one i j∈span i j :=
    AddSubgroup.mem_sup.mpr ⟨_,AddSubgroup.mem_zmultiples _,0,AddSubgroup.zero_mem _,add_zero _⟩
  have b : three i j-one i j∈span i j :=
    AddSubgroup.mem_sup.mpr ⟨0,AddSubgroup.zero_mem _,_,AddSubgroup.mem_zmultiples _,zero_add _⟩
  exact ⟨a,b,by rw [show last i j-one i j=(two i j-one i j)-(three i j-one i j) by
    unfold last;abel]; exact (span i j).sub_mem a b⟩

theorem size (h : Reading s n p b) (hp : 0<p) :
    Fintype.card (multiples n (A s i j).ker) ≤ p^2 * b^3 := by
  have r := (h.blocks (Fin 3)).small (span i j)
  rw [Fintype.card_fin] at r
  exact r.trans (Nat.mul_le_mul_right _ (span_small i j hp h.torsion))

omit [Fintype Y] in
theorem coeffs (f : X → ℂ) :
    prob (S s) (copies 3 f) (one i j) = prob s f i ^ 2 * prob s f j ∧
    prob (S s) (copies 3 f) (two i j) = prob (S s) (copies 3 f) (one i j) ∧
    prob (S s) (copies 3 f) (three i j) = prob (S s) (copies 3 f) (one i j) ∧
    prob (S s) (copies 3 f) (last i j) = prob s f (i+i-j)*prob s f j ^ 2 := by
  have e (l : Fin 3 → Y) :
      prob (S s) (copies 3 f) l = ∏ x, prob s f (l x) := by
    exact prob_power s f l
  simp only [e,one,two,three,last_eq,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ]
  exact ⟨by ring,by ring,by ring,by ring⟩

end Tri

end
end AbelPauli
#print axioms AbelPauli.Tri.size
#print axioms AbelPauli.Tri.coeffs
