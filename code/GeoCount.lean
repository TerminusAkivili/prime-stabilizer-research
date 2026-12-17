import GeoMinor
open Finset Real
open scoped Classical Matrix
namespace Planar.Geometry
noncomputable section
variable {L X Y : Type} [AddCommGroup L] [AddCommGroup X] [AddCommGroup Y]
  (a : L →+ X) (b : L →+ Y)

theorem kernel_pair (inj : Function.Injective (fun i => (a i,b i))) :
    Nat.card ↥(a.ker ⊔ b.ker) = Nat.card a.ker * Nat.card b.ker := by
  let f : a.ker × b.ker → ↥(a.ker ⊔ b.ker) :=
    fun p => ⟨p.1.val+p.2.val,AddSubgroup.mem_sup.mpr
      ⟨_,p.1.property,_,p.2.property,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x,y⟩ ⟨x',y'⟩ e
      have h : x.val + y.val = x'.val + y'.val := congrArg Subtype.val e
      have k := congrArg b h
      have t := congrArg a h
      simp only [map_add,AddMonoidHom.mem_ker.mp y.property,
        AddMonoidHom.mem_ker.mp y'.property,add_zero] at k
      simp only [map_add,AddMonoidHom.mem_ker.mp x.property,
        AddMonoidHom.mem_ker.mp x'.property,zero_add] at t
      have tx := (AddMonoidHom.mem_ker.mp x.property).trans (AddMonoidHom.mem_ker.mp x'.property).symm
      have ty := (AddMonoidHom.mem_ker.mp y.property).trans (AddMonoidHom.mem_ker.mp y'.property).symm
      exact Prod.ext (Subtype.ext (inj (Prod.ext tx k))) (Subtype.ext (inj (Prod.ext t ty)))
    · rintro ⟨z,hz⟩
      obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hz
      exact ⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_prod]

variable [Fintype L]

theorem image_count :
    Fintype.card L = (univ.image a).card * Nat.card a.ker := by
  have e : (a.range : Set X) = ↑(univ.image a) := by
    ext x
    simp
  have c : Nat.card a.range = (univ.image a).card := by
    change Nat.card ↥(a.range : Set X) = _
    rw [e]
    change Nat.card ↥(univ.image a) = _
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [← Nat.card_eq_fintype_card,AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup a.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange a).toEquiv,c]

theorem pieces_count (inj : Function.Injective (fun i => (a i,b i))) :
    Fintype.card (Pieces a b) * Fintype.card L =
      (univ.image a).card * (univ.image b).card := by
  have e : Fintype.card L = Fintype.card (Pieces a b) * (Nat.card a.ker * Nat.card b.ker) := by
    rw [← kernel_pair a b inj,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _
  have hp : 0 < Nat.card a.ker * Nat.card b.ker := mul_pos Nat.card_pos Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hp
  calc
    _ = Fintype.card L * (Fintype.card (Pieces a b) * (Nat.card a.ker * Nat.card b.ker)) := by ring
    _ = Fintype.card L * Fintype.card L := by rw [← e]
    _ = _ := by
      exact (congrArg₂ (· * ·) (image_count a) (image_count b)).trans (by ring)

end
end Planar.Geometry
#print axioms Planar.Geometry.pieces_count
