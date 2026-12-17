import TriChirp
open Finset Real AffinePhase Gauss ComplexConjugate
open scoped Classical
namespace Planar.Chirps
noncomputable section
variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)

def ann (L : Submodule F V) : Submodule F (V →ₗ[F] F) where
  carrier := {l | ∀ x ∈ L, l x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by intro l g hl hg x hx; rw [LinearMap.add_apply,hl x hx,hg x hx,add_zero]
  smul_mem' := by intro a l hl x hx; rw [LinearMap.smul_apply,hl x hx,smul_zero]

def nu (L : Submodule F V) [Fintype (ann L)] : ℂ := (Fintype.card (ann L):ℂ)⁻¹

theorem filter_space (L : Submodule F V) [Fintype (ann L)] (s : V) :
    nu L * (∑ l : ann L, χ (l.val s)) = if s∈L then 1 else 0 := by
  by_cases h : s ∈ L
  · have he (l : ann L) : l.val s = 0 := l.property s h
    simp only [he,AddChar.map_zero_eq_one,sum_const,card_univ,nsmul_eq_mul,
      mul_one,if_pos h,nu]
    exact inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_pos (α:=ann L)).ne')
  · obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem h
    let j : ann L := ⟨f,fun _ ht => hk ht⟩
    have e : (∑ l : ann L, χ (l.val s)) = 0 := by
      apply vanishes _ j (χ (f s))
      · intro t
        exact hf (ZMod.injective_stdAddChar (t.trans (AddChar.map_zero_eq_one _).symm))
      · intro l
        simp [j,AddChar.map_add_eq_mul,mul_comm]
    rw [e,mul_zero,if_neg h]

abbrev Source (L : Submodule F V) := L × ann L

def clock (L : Submodule F V) (B : Bil p V) : Source L →ₗ[F] V →ₗ[F] F :=
  ((polar B).comp (L.subtype.comp (LinearMap.fst F _ _))) +
    (ann L).subtype.comp (LinearMap.snd F _ _)

theorem difference (L : Submodule F V) [Fintype L] [Fintype (ann L)] (B : Bil p V)
    (odd : (2:F)≠0) (x y : V) :
    phase L B x*conj (phase L B y) =
      ∑ z : Source L, nu L * unitEntry z.1.val ((2:F)⁻¹ • (x-y)) *
        χ (clock L B z ((2:F)⁻¹ • (x+y))) := by
  let s := (2:F)⁻¹ • (x+y)
  let d := (2:F)⁻¹ • (x-y)
  have h : s+d = x := midpoint odd x y
  have k : s-d = y := by
    rw [show s-d=(2:F)⁻¹ • (x+y) - (2:F)⁻¹ • (x-y) from rfl,← smul_sub,
      show x+y-(x-y)=y+y by abel,← two_smul F,inv_smul_smul₀ odd]
  have e := midpoint_value L B odd s d
  rw [h,k] at e
  rw [e,Fintype.sum_prod_type]
  change _ = ∑ i : L, ∑ l : ann L, nu L * unitEntry i.val d * χ (clock L B (i,l) s)
  by_cases hd : d ∈ L
  · let j : L := ⟨d,hd⟩
    have hc (l : ann L) : clock L B (j,l) s = polar B d s + l.val s := rfl
    rw [sum_eq_single j]
    · have hu : unitEntry j.val d = 1 := if_pos rfl
      simp only [hu,mul_one,hc,AddChar.map_add_eq_mul,← mul_sum]
      rw [mul_left_comm,filter_space]
      by_cases hs : s ∈ L <;> simp [hs,hd]
    · intro i _ hij
      have hi : i.val≠d := fun e => hij (Subtype.ext e)
      simp [unitEntry,hi]
    · simp
  · have hi (i : L) : i.val ≠ d := fun e => hd (e ▸ i.property)
    simp [hd,unitEntry,hi]

def port {A : Type} [AddCommGroup A] [Module F A] (L : Submodule F V) (B : Bil p V)
    (read : V →ₗ[F] A) (write : A →ₗ[F] V) :
    Source L →ₗ[F] A × (A →ₗ[F] F) :=
  (read.comp (L.subtype.comp (LinearMap.fst F _ _))).prod
    ((clock L B).compl₂ write)

def kernel {A : Type} [AddCommGroup A] [Module F A] (t : A × (A →ₗ[F] F)) (v : A × A) :=
  unitEntry t.1 ((2:F)⁻¹ • (v.1-v.2)) * χ (t.2 ((2:F)⁻¹ • (v.1+v.2)))

variable {A B C : Type} [AddCommGroup A] [Module (ZMod p) A]
    [AddCommGroup B] [Module (ZMod p) B] [AddCommGroup C] [Module (ZMod p) C]
abbrev triple (A B C : Type) := A × B × C
variable (L : Submodule (ZMod p) (triple A B C)) (T : Bil p (triple A B C))

def west := port L T (LinearMap.fst F _ _) (LinearMap.inl F _ _)
def north := port L T ((LinearMap.fst F _ _).comp (LinearMap.snd F _ _))
  ((LinearMap.inr F _ _).comp (LinearMap.inl F _ _))
def east := port L T ((LinearMap.snd F _ _).comp (LinearMap.snd F _ _))
  ((LinearMap.inr F _ _).comp (LinearMap.inr F _ _))

theorem factor (z : Source L) (x : A × A) (y : B × B) (w : C × C) :
    kernel (west L T z) x * kernel (north L T z) y * kernel (east L T z) w =
    unitEntry z.1.val ((2:F)⁻¹ • ((x.1,y.1,w.1)-(x.2,y.2,w.2))) *
      χ (clock L T z ((2:F)⁻¹ • ((x.1,y.1,w.1)+(x.2,y.2,w.2)))) := by
  let r := (2:F)⁻¹
  let X := r • (x.1+x.2)
  let Y := r • (y.1+y.2)
  let W := r • (w.1+w.2)
  let l := clock L T z
  have h {D E : Type} (v k : D × E) : unitEntry v k = unitEntry v.1 k.1*unitEntry v.2 k.2 := by
    by_cases hv : v.1=k.1 <;> simp [unitEntry,hv,Prod.ext_iff]
  rw [h,h (D:=B)]
  have e : χ (l (X,Y,W)) = χ (l (X,0,0)) * χ (l (0,Y,0)) * χ (l (0,0,W)) := by
    rw [show (X,Y,W)=(X,0,0)+(0,Y,0)+(0,0,W) by simp,map_add l,map_add l,
      AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
  change (unitEntry z.1.val.1 (r • (x.1-x.2))*χ (l (X,0,0))) *
    (unitEntry z.1.val.2.1 (r • (y.1-y.2))*χ (l (0,Y,0))) *
    (unitEntry z.1.val.2.2 (r • (w.1-w.2))*χ (l (0,0,W))) =
    unitEntry z.1.val.1 (r • (x.1-x.2)) * (unitEntry z.1.val.2.1 (r • (y.1-y.2)) *
    unitEntry z.1.val.2.2 (r • (w.1-w.2))) * χ (l (X,Y,W))
  rw [e]
  ring
end
end Planar.Chirps
#print axioms Planar.Chirps.difference
#print axioms Planar.Chirps.factor
