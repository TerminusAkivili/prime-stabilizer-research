import DecoderGate
import FourthBound

/- The logical Weyl coefficient on each decoded branch is an
ordinary Fourier transform of a row of input coefficients. -/
open Finset RankTransfer RegisterPath ComplexConjugate Fidelity
open scoped Classical
namespace Weyl.Decode
noncomputable section
attribute [local instance] Gauss.dualFinite
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [Fintype X]
    {f : ZMod p × X → ℂ}
open PrimeFourier

abbrev Axis (p : ℕ) [Fact p.Prime] (X : Type) [AddCommGroup X] [Module (ZMod p) X] :=
  (ZMod p × X) × ZMod p × Dual p X

def pack (p : ℕ) [Fact p.Prime] (X : Type) [AddCommGroup X] [Module (ZMod p) X] :
    Axis p X ≃ Label p (ZMod p × X) where
  toFun z := (z.1, (z.2.1 • LinearMap.id).coprod z.2.2)
  invFun z := (z.1,z.2 (1,0),z.2.comp (LinearMap.inr (ZMod p) (ZMod p) X))
  left_inv z := by apply Prod.ext; · rfl
                   apply Prod.ext; · simp
                   apply LinearMap.ext; intro a; simp
  right_inv z := by
    apply Prod.ext; · rfl
    apply LinearMap.ext
    rintro ⟨a,u⟩
    change z.2 (1,0)*a + z.2 (0,u)=z.2 (a,u)
    rw [mul_comm,← smul_eq_mul,← map_smul,← map_add]
    simp

omit [Fintype X] in
theorem pack_eval (z : Axis p X) (s : F) (x : X) :
    (pack p X z).2 (s,x) = z.2.1*s + z.2.2 x := rfl

def includeLabel (i : Dir p X) (u : Label p X) (t : F) : Axis p X :=
  let l := t • i.2.2 + u.2
  ((t,u.1 + t • i.1),2*i.2.1*t+i.2.2 u.1 - l i.1,l)

def row (f : F × X → ℂ) (z : Dir p X × Label p X) (t : F) :=
  χ (phase z.1 t z.2.1) * coeff f (pack p X (includeLabel z.1 z.2 t))

def term (i : Dir p X) (b : F) (f : F × X → ℂ) (x : X) (s : F) :=
  χ (s*b+phase i s x)*f (s,x+s • i.1)

omit [Fintype X] in
theorem term_eq (i : Dir p X) (b : F) (f : F × X → ℂ) (u : Label p X)
    (s t : F) (x : X) :
    conj (term i b f x s) * (χ (u.2 x) * term i b f (x+u.1) (s+t)) =
      χ (t*b)*(χ (phase i t u.1)*(conj (f (s,x+s • i.1)) *
        shift (pack p X (includeLabel i u t)) f (s,x+s • i.1))) := by
  have e : -(s*b+phase i s x)+(u.2 x+((s+t)*b+phase i (s+t) (x+u.1))) =
      t*b+(phase i t u.1+(pack p X (includeLabel i u t)).2 (s,x+s • i.1)) := by
    rw [pack_eval]
    simp only [phase,includeLabel,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
      smul_eq_mul]
    ring
  have a : (s,x+s • i.1)+(pack p X (includeLabel i u t)).1 =
      (s+t,x+u.1+(s+t) • i.1) := by
    simp [pack,includeLabel,add_smul]; abel
  rw [term,term,shift,a,map_mul,← AddChar.map_neg_eq_conj]
  have h := congrArg (fun r => χ r) e
  simp only [AddChar.map_add_eq_mul (x:=t*b),
    AddChar.map_add_eq_mul (x:=phase i t u.1)] at h
  rw [AddChar.map_add_eq_mul,AddChar.map_add_eq_mul χ (u.2 x)] at h
  linear_combination conj (f (s,x+s • i.1)) * f (s+t,x+u.1+(s+t) • i.1) * h

theorem expand (i : Dir p X) (b : F) (f : F × X → ℂ) (u : Label p X) :
    (p:ℂ) * coeff (out i b f) u = ∑ x, ∑ s, ∑ r,
      conj (term i b f x s) * (χ (u.2 x) * term i b f (x+u.1) r) := by
  rw [coeff,bracket,Finset.mul_sum]
  refine sum_congr rfl (fun x _ => ?_)
  have e (x : X) : out i b f x=normal F * ∑ s, term i b f x s := out_formula _ _ _ _
  rw [shift,e,e,map_mul,map_sum]
  have n := normal_gram F
  rw [ZMod.card] at n
  calc
    _ = (conj (normal F)*normal F*p)*((∑ s, conj (term i b f x s))*
        (χ (u.2 x)*∑ r, term i b f (x+u.1) r)) := by ring
    _ = _ := by rw [n,one_mul,Finset.mul_sum,sum_mul_sum]

theorem row_eq (i : Dir p X) (b : F) (f : F × X → ℂ) (u : Label p X) :
    (p:ℂ)*coeff (out i b f) u = four χ (row f (i,u)) b := by
  let e : X × F × F ≃ F × F × X :=
    { toFun := fun v => (v.2.2-v.2.1,v.2.1,v.1+v.2.1 • i.1)
      invFun := fun v => (v.2.2-v.2.1 • i.1,v.2.1,v.2.1+v.1)
      left_inv := by intro v; simp
      right_inv := by intro v; simp }
  rw [expand,four]
  simp only [row,coeff,bracket,Fintype.sum_prod_type,Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv e
  rintro ⟨x,s,r⟩
  dsimp only [e,Equiv.coe_fn_mk]
  simpa only [add_sub_cancel] using term_eq i b f u s (r-s) x

end
end Weyl.Decode
#print axioms Weyl.Decode.row_eq
