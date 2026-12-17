import TriCode
open Finset AffinePhase Gauss ComplexConjugate
open scoped Classical
namespace Planar.Chirps
noncomputable section
variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
abbrev Bil (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V] :=
  V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p

def phase (L : Submodule F V) (B : Bil p V) (x : V) :=
  if x ∈ L then χ (B x x) else 0

theorem center {f : V → ℂ} (hf : Stabilizer p f) :
    ∃ (o : V) (L : Submodule F V) (B : Bil p V) (l : V →ₗ[F] F) (c : ℂ),
      ∀ x, f x = c * χ (l x) * phase L B (x-o) := by
  obtain ⟨o,L,q,ho,supp,eq,T,t,hq⟩ := hf
  obtain ⟨r,hr⟩ := LinearMap.exists_extend (LinearMap.id : L →ₗ[F] L)
  let B : Bil p V := (LinearMap.compl₂ T r).comp r
  let l := t.comp r
  refine ⟨o,L,B,l,f o * χ (q 0-l o),?_⟩
  intro x
  by_cases hx : x-o ∈ L
  · let z : L := ⟨x-o,hx⟩
    have e : r (x-o) = z := LinearMap.congr_fun hr z
    have hl : l x - l o = t z := by
      rw [← map_sub]
      exact congrArg t e
    have hB : B (x-o) (x-o) = T z z := by
      change T (r (x-o)) (r (x-o)) = _
      rw [e]
    rw [phase,if_pos hx,hB]
    have h := eq z
    change f (o+(x-o)) = _ at h
    rw [add_sub_cancel] at h
    rw [h,hq z]
    simp only [mul_assoc,← AddChar.map_add_eq_mul]
    rw [← hl]
    ring_nf
  · have he : f x=0 := by simpa using not_not.mp (mt (supp _).mp hx)
    simp [phase,hx,he]

theorem rotate_mem (L : Submodule F V) {a b : F} (h : a^2+b^2 = -1) (x y : V) :
    a • x + b • y ∈ L ∧ -b • x + a • y ∈ L ↔ x ∈ L ∧ y ∈ L := by
  constructor
  · rintro ⟨h₁,h₂⟩
    have e₁ : -a • (a • x + b • y) + b • (-b • x + a • y) = x := by
      calc
        _ = (-(a^2+b^2)) • x := by module
        _ = x := by rw [h,neg_neg,one_smul]
    have e₂ : -b • (a • x + b • y) + -a • (-b • x + a • y) = y := by
      calc
        _ = (-(a^2+b^2)) • y := by module
        _ = y := by rw [h,neg_neg,one_smul]
    exact ⟨e₁ ▸ L.add_mem (L.smul_mem (-a) h₁) (L.smul_mem b h₂),
      e₂ ▸ L.add_mem (L.smul_mem (-b) h₁) (L.smul_mem (-a) h₂)⟩
  · rintro ⟨hx,hy⟩
    exact ⟨L.add_mem (L.smul_mem a hx) (L.smul_mem b hy),
      L.add_mem (L.smul_mem (-b) hx) (L.smul_mem a hy)⟩

theorem rotate (L : Submodule F V) (B : Bil p V) {a b : F} (h : a^2+b^2 = -1) (x y : V) :
    phase L B x * phase L B y =
    conj (phase L B (a • x+b • y)) * conj (phase L B (-b • x+a • y)) := by
  have eq : B (a • x+b • y) (a • x+b • y)+B (-b • x+a • y) (-b • x+a • y) =
      -(B x x+B y y) := by
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    linear_combination (B x x+B y y)*h
  have e (v w : V) : phase L B v*phase L B w =
      if v∈L ∧ w∈L then χ (B v v+B w w) else 0 := by
    by_cases hv : v∈L <;> by_cases hw : w∈L <;> simp [phase,hv,hw,AddChar.map_add_eq_mul]
  rw [← map_mul,e,e,eq]
  simp only [rotate_mem L h]
  split
  · rw [AddChar.map_neg_eq_conj,starRingEnd_self_apply]
  · simp

def polar (B : Bil p V) : Bil p V :=
  (2:F) • (B + B.flip)

theorem midpoint_value (L : Submodule F V) (B : Bil p V) (odd : (2:F)≠0) (s d : V) :
    phase L B (s+d)*conj (phase L B (s-d)) =
      if s ∈ L ∧ d ∈ L then χ (polar B d s) else 0 := by
  have good : s+d ∈ L ∧ s-d ∈ L ↔ s∈L ∧ d∈L := by
    constructor
    · rintro ⟨hx,hy⟩
      have h₁ := L.smul_mem (2:F)⁻¹ (L.add_mem hx hy)
      have h₂ := L.smul_mem (2:F)⁻¹ (L.sub_mem hx hy)
      rw [show s+d+(s-d)=s+s by abel,← two_smul F,inv_smul_smul₀ odd] at h₁
      rw [show s+d-(s-d)=d+d by abel,← two_smul F,inv_smul_smul₀ odd] at h₂
      exact ⟨h₁,h₂⟩
    exact fun h => ⟨L.add_mem h.1 h.2,L.sub_mem h.1 h.2⟩
  simp only [← good]
  by_cases hx : s+d ∈ L
  · by_cases hy : s-d ∈ L
    · rw [phase,phase,if_pos hx,if_pos hy,if_pos ⟨hx,hy⟩,← AddChar.map_neg_eq_conj,
        ← AddChar.map_add_eq_mul]
      congr 1
      simp only [polar,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,
        LinearMap.smul_apply,LinearMap.flip_apply,smul_eq_mul]
      ring
    · simp [phase,hy]
  · simp [phase,hx]

end
end Planar.Chirps
#print axioms Planar.Chirps.rotate
#print axioms Planar.Chirps.midpoint_value
