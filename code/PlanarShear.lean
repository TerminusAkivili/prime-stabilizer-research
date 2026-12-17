import PlanarProduct
import PrimeFourier
open Finset ComplexConjugate RankTransfer PrimeWitness
open scoped BigOperators
namespace Planar
noncomputable section
variable {F : Type} [Field F]

def shiftPair (t : F) (x : Pair F) := (x.1+t,x.2-t)

def slide (t : F) : Equiv.Perm (Pair F) where
  toFun := shiftPair t
  invFun := shiftPair (-t)
  left_inv x := by ext <;> simp [shiftPair]
  right_inv x := by ext <;> simp [shiftPair]

def shearMap (t : F) : Equiv.Perm (Pair F) where
  toFun := shear t
  invFun := shear (-t)
  left_inv x := by rw [PrimeWitness.shear_law]; simp [shear]
  right_inv x := by rw [PrimeWitness.shear_law]; simp [shear]

theorem shear_difference (t u : F) :
    (shearMap u).symm.trans (shearMap t) = shearMap (t-u) := by
  ext x : 1
  change shear t (shear (-u) x) = _
  rw [PrimeWitness.shear_law,← sub_eq_add_neg]
  rfl

abbrev ShearGate (p : ℕ) := Gate Unit (Label p) (ZMod p) Unit

variable {p : ℕ} [Fact p.Prime]

def simpleGate (p : ℕ) [Fact p.Prime] : ShearGate p := fun t w _ x z =>
  ZMod.stdAddChar (w () 0*t + w () 1*(z.1+z.2)) *
    permK ((shearMap t).trans (slide (w () 2))) x z

theorem simple_fixed (t : ZMod p) (w : Unit → Label p)
    (h : ∀ k, (one p).mark k (w k) = false) (r : Unit) (x z : Pair (ZMod p)) :
    simpleGate p t w r x z = ZMod.stdAddChar (w () 0*t) * permK (shearMap t) x z := by
  obtain ⟨h1,h2⟩ : w () 1 = 0 ∧ w () 2 = 0 := by
    simpa [one,wide] using h ()
  simp [simpleGate,h1,h2,permK,slide,shiftPair]

theorem simple_valid (p : ℕ) [Fact p.Prime] : Valid (one p) (simpleGate p) shearMap := by
  constructor
  · simp [one,wide]
  · intro t r
    funext x z
    simp [simpleGate,permK,slide,shiftPair]
  · intro t w r h
    exact ⟨_,simple_fixed t w h r⟩
  · intro t w v
    have e (a : Unit) : mass (applyK (simpleGate p t w a) v) = mass v :=
      monomial _ ((shearMap t).trans (slide (w () 2)))
        (fun z => ZMod.stdAddChar (w () 0*t + w () 1*(z.1+z.2)))
        (fun _ => AddChar.norm_apply _ _) (fun _ _ => rfl) v
    simp [e,one]

def component (e : Label p) (u v k : ZMod p) :=
  ZMod.stdAddChar (u*v*k+e 0*u+e 1*v+e 2*k)

def inject (e : Label p) (u v c y : ZMod p) :=
  (p:ℂ)⁻¹ * ∑ k, ZMod.stdAddChar (c*k-y*k)*component e u v k

theorem addition (e : Label p) (u v c y : ZMod p) :
    inject e u v c y =
    if y=c+u*v+e 2 then ZMod.stdAddChar (e 0*u+e 1*v) else 0 := by
  have term (k : ZMod p) :
      ZMod.stdAddChar (c*k-y*k)*component e u v k =
      ZMod.stdAddChar (e 0*u+e 1*v) *
        (conj (ZMod.stdAddChar (y*k)) * ZMod.stdAddChar ((c+u*v+e 2)*k)) := by
    simp only [component,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [inject,term,← mul_sum,Coherent.orthogonal (F:=ZMod p) ZMod.stdAddChar
    (ZMod.isPrimitive_stdAddChar p),ZMod.card]
  split
  · field_simp
  · ring

theorem simple_compute (t : ZMod p) (w : Unit → Label p) (r : Unit)
    (x z : Pair (ZMod p)) :
    simpleGate p t w r x z =
    if x.1+x.2=z.1+z.2 then inject (w ()) t (z.1+z.2) z.1 x.1 else 0 := by
  rw [simpleGate,addition,permK]
  have h : x = ((shearMap t).trans (slide (w () 2))) z ↔
      x.1+x.2=z.1+z.2 ∧ x.1=z.1+t*(z.1+z.2)+w () 2 := by
    simp only [Equiv.trans_apply,slide,shearMap,Equiv.coe_fn_mk,shiftPair,shear,Prod.ext_iff]
    constructor
    · rintro ⟨h,g⟩
      exact ⟨by rw [h,g]; ring,h⟩
    · rintro ⟨h,g⟩
      exact ⟨g,by linear_combination h-g⟩
  simp only [h,ite_and,mul_ite,mul_one,mul_zero]
end
end Planar
#print axioms Planar.simple_compute
#print axioms Planar.simple_valid

