import SynthField
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}

/-- Elements of L at which every embedding is compatible with conjugation. -/
def good (L : Subfield ℂ) : Subfield ℂ where
  carrier := {z | ∃ x y : L,x.val=z ∧ y.val=conj z ∧ ∀ σ : L →+* ℂ, σ y = conj (σ x)}
  one_mem' := ⟨1,1,rfl,by simp,by simp⟩
  zero_mem' := ⟨0,0,rfl,by simp,by simp⟩
  add_mem' := by
    rintro _ _ ⟨x,y,rfl,hy,h⟩ ⟨u,v,rfl,hv,k⟩
    exact ⟨x+u,y+v,rfl,by simp [hy,hv],fun σ => by simp [h σ,k σ]⟩
  neg_mem' := by
    rintro _ ⟨x,y,rfl,hy,h⟩
    exact ⟨-x,-y,rfl,by simp [hy],fun σ => by simp [h σ]⟩
  mul_mem' := by
    rintro _ _ ⟨x,y,rfl,hy,h⟩ ⟨u,v,rfl,hv,k⟩
    exact ⟨x*u,y*v,rfl,by simp [hy,hv],fun σ => by simp [h σ,k σ]⟩
  inv_mem' := by
    rintro _ ⟨x,y,rfl,hy,h⟩
    exact ⟨x⁻¹,y⁻¹,rfl,by simp [hy],fun σ => by simp [h σ]⟩

theorem good_sub : good L ≤ L := by
  rintro _ ⟨x,_,rfl,_⟩
  exact x.property

theorem good_star (e : z∈good L) : conj z∈good L := by
  obtain ⟨x,y,rfl,r,h⟩ := e
  exact ⟨y,x,r,by simp,fun σ => by simp [h σ]⟩

theorem good_apply (e : z∈good L) (σ : L →+* ℂ) {x y : L}
    (a : x.val=z) (b : y.val=conj z) : σ y=conj (σ x) := by
  obtain ⟨u,v,m,n,h⟩ := e
  rw [show x=u from Subtype.ext (a.trans m.symm),show y=v from Subtype.ext (b.trans n.symm)]
  exact h σ

theorem good_root (e : root p∈L) : root p∈good L := by
  let x : L := ⟨_,e⟩
  refine ⟨x,x⁻¹,rfl,(root_dagger p).symm,fun σ => ?_⟩
  have u : IsPrimitiveRoot (L.subtype x) (period p) := primitive p
  have t := (u.of_map_of_injective L.subtype.injective).map_of_injective σ.injective
  have d := t.norm'_eq_one (by have := period_gt p;omega)
  rw [map_inv₀];apply inv_eq_of_mul_eq_one_left
  rw [Complex.conj_mul',d];simp

structure Kron (L : Subfield ℂ) : Prop where
  finite : FiniteDimensional ℚ L
  compatible : L ≤ good L

theorem base_kron (p : ℕ) [Fact p.Prime] : Kron (K p) :=
  ⟨field_finite p,K_le (good_root (root_K p))⟩

theorem Kron.star (k : Kron L) (a : z∈L) : conj z∈L :=
  good_sub (good_star (k.compatible a))

def Common (p : ℕ) [Fact p.Prime] {Y : Type} (t : Y → ℂ) :=
  ∃ L : Subfield ℂ,Kron L ∧ K p ≤ L ∧ ∀ i,t i∈L

end
end Synthesis
#print axioms Synthesis.base_kron
#print axioms Synthesis.Kron.star
