import PrimeUnitary
import DecoderGate
open Finset RankTransfer RegisterPath Postselect AbelPauli
open scoped Classical
namespace PrimeCircuit
noncomputable section
variable {p n m : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module (ZMod p) X] [Module (ZMod p) Y] [Module (ZMod p) Z]

open Weyl.Decode
attribute [local instance] Gauss.dualFinite

def coherent (i : Dir p X) (z : (F × X) × F × X) : ℂ := gate i z.2.1 (z.1,z.2.2)

theorem coherent_form (i : Dir p X) :
    Gauss.Form p (coherent i) := by
  apply Gauss.Form.mul
  · apply Gauss.Form.mul (Gauss.Form.const _ _)
    apply Gauss.Form.mul
    · exact Gauss.Form.phase (q:=fun z : (F × X) × F × X => z.1.1*z.2.1)
        (Gauss.Aff.times (f:=fun z : (F × X) × F × X => z.1.1)
          (g:=fun z : (F × X) × F × X => z.2.1)
          (by intro x y; simp) (by intro x y; simp))
    · exact Gauss.Form.phase (q:=fun z : (F × X) × F × X => phase i z.1.1 z.2.2)
        (Gauss.Aff.times (f:=fun z : (F × X) × F × X => z.1.1)
          (g:=fun z : (F × X) × F × X => i.2.1*z.1.1+i.2.2 z.2.2)
          (by intro x y; simp) (by intro x y; simp; ring))
  · exact Gauss.Form.delta (p:=p) (a:=fun z : (F × X) × F × X => z.1.2)
      (b:=fun z : (F × X) × F × X => z.2.2+z.1.1 • i.1)
      (by intro x y; simp) (by intro x y; simp [add_smul];abel)

theorem coherent_gram (i : Dir p X) (f g : F × X → ℂ) :
    bracket (kernel (coherent i) f) (kernel (coherent i) g) = bracket f g := by
  refine Eq.trans ?_ ((Weyl.Decode.complete i).complete f g)
  unfold bracket
  rw [Fintype.sum_prod_type]
  rfl

theorem physical_read (odd : (2:F)≠0) (i : Dir p X) :
    Schedule p (fun b => kernel (gate i b)) := by
  have h := gaussian_turn odd (coherent_form i) (coherent_gram i) rfl
  let e : F ≃ Unit × F := ⟨fun b => ((),b),Prod.snd,fun _ => rfl,fun _ => rfl⟩
  have m := (h.seq (Schedule.read (X:=F) (Y:=X))).reindex e
  exact m

end
end PrimeCircuit
#print axioms PrimeCircuit.physical_read
