import GeoRectangle
import GeoFee
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

open Board RankTransfer
variable {X Y F Q : Type} {m : ℕ}

abbrev Tandem (X Y : Type) := (X × X) × Y × Y

def places (u : Corner) : Board (Tandem X Y) :=
  (duo (A u 1) (-(A u 1))).join (duo (B u 1) (-(B u 1)))

theorem places_width (u : Corner) :
    width (places (X:=X) (Y:=Y) u).sites = u.wid := by
  have e : (places (X:=X) (Y:=Y) u).sites = square (A u 1) (B u 1) := by
    ext z
    simp only [places,square,sites,duo,mem_union,mem_singleton,mem_insert]
    tauto
  rw [e,width_rectangle u zero_lt_one,one_mul]

def pairing (Q F : Type) (m : ℕ) :
    Tandem (Q × (Fin m → F)) (Fin m → F) ≃ Cell Q (Data F m) where
  toFun v := ((v.1.1.1,v.1.2.1),zip v.1.1.2 v.2.1,zip v.1.2.2 v.2.2)
  invFun x := (((x.1.1,fun i => (x.2.1 i).1),(x.1.2,fun i => (x.2.2 i).1)),
    (fun i => (x.2.1 i).2), fun i => (x.2.2 i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem pairing_wire (Q F : Type) (m : ℕ) :
    wire Q (Data F m) ∘ pairing Q F m =
      external (link (Q × (Fin m → F))) (link (Fin m → F)) := by
  funext v
  change pack (wire Q (Data F m)) v.1.1 v.2.1 v.1.2 v.2.2 = _
  rw [packed_wire]
  by_cases e : v.1.1=v.1.2 <;> simp [external,link,direct,e]

theorem pairing_val [Fintype F] [Fintype Q] (S : Ordinary) (u : Corner)
    (T : MatrixAt Q (Data F m)) :
    S.val (places u) (T ∘ pairing Q F m) = S.val (rect u 1) (flatten (pack T)) := by
  let l (x : Tandem (Q × (Fin m → F)) (Fin m → F)) :=
    (x.1.1,x.2.1,x.1.2,x.2.2)
  let r (x : (Q × (Fin m → F)) × (Fin m → F) × (Q × (Fin m → F)) × (Fin m → F)) :=
    ((x.1,x.2.2.1),x.2.1,x.2.2.2)
  have f : (rect u 1).Follows (places u) l :=
    fun _ _ _ h => ⟨h.1.1,h.2.1,h.1.2,h.2.2⟩
  have g : (places u).Follows (rect u 1) r :=
    fun _ _ _ h => ⟨⟨h.1,h.2.2.1⟩,h.2.1,h.2.2.2⟩
  exact S.relabel (flatten (pack T)) f g (fun _ => rfl)

theorem same_bracket [Fintype X] [Fintype Y] (e : X ≃ Y) (f g : Y → ℂ) :
    bracket (f ∘ e) (g ∘ e) = bracket f g :=
  Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem same_mass [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℂ) :
    mass (f ∘ e) = mass f := Fintype.sum_equiv e _ _ (fun _ => rfl)

end
end Planar.Geometry
#print axioms Planar.Geometry.pairing_wire
#print axioms Planar.Geometry.pairing_val
