import PlanarSwitch
open Finset Coherent
open scoped BigOperators
namespace Planar
noncomputable section
namespace Switch

abbrev Labels (p : ℕ) := Fin 5 → Label p
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)

/-- Rescale the input forms by a and a⁻¹ in opposite slots. -/
def rescale (a : Fˣ) (e : Label p) : Label p :=
  ![a.val⁻¹*e 0,e 1,a.val*e 2]

def tag (e : Label p) (x y : F) := χ (e 0*x+e 1*y)
def scratch (d t : F) (e : Labels p) := t^2-d+e 0 2
def drift (e : Labels p) := e 3 2-e 2 2
def defect (e : Labels p) := -(e 1 2)
def factor (d b : F) := 1+(d-1)*b

def theta (d t : F) (e : Labels p) (u v : Fˣ) (b D w : F) :=
   tag (e 0) t t * tag (rescale v (e 1)) b b *
   tag (rescale u (e 2)) w w * tag (rescale u (e 3)) (factor d b) (scratch d t e) *
   tag (e 4) (-2*b) D

def engine (d t : F) (e : Labels p) (u v : Fˣ) :=
  coeff d (scratch d t e) (u.val*drift e) (v.val*defect e) (theta d t e u v)

def gate (d : F) : Gate (Fin 5) (Label p) F (Choices F) :=
  fun t e a x y => χ (-(digit d t * a.2.2.2)) *
    liftK (witnessK χ (e 4 2) (engine d t e a.1 a.2.1) a.2.2.1 a.2.2.2) x y

theorem normalized (d t : F) (e : Labels p) (u v : Fˣ) (b D w : F) :
    ‖theta d t e u v b D w‖ ≤ 1 := by
  simp [theta,tag,AddChar.norm_apply]

theorem ideal (two : (2:F) ≠ 0) (odd : ringChar F ≠ 2)
    {d : F} (hd : ¬IsSquare d) (t : F) (a : Choices F) :
    gate d t 0 a = permK (change d t) := by
  have e : engine d t 0 a.1 a.2.1 =
      coeff d (t^2-d) 0 0 (fun _ _ _ => 1) := by
    have ht : theta d t 0 a.1 a.2.1 = fun _ _ _ => 1 := by
      funext b D w
      simp [theta,tag,rescale,-ZMod.inv_coe_unit]
    simp [engine,scratch,drift,defect,ht]
  funext x y
  rw [gate,e,Pi.zero_apply,Pi.zero_apply,
    clean_lift χ two odd hd t (fun _ _ _ => 1) (fun _ _ _ => rfl),coeff_fixed odd hd t,one_mul]

theorem clean (two : (2:F) ≠ 0) (odd : ringChar F ≠ 2)
    {d : F} (hd : ¬IsSquare d) (t : F) (e : Labels p) (a : Choices F)
    (h : ∀ k, (five p).mark k (e k) = false) :
    ∃ c : ℂ, ∀ x y, gate d t e a x y = c*permK (change d t) x y := by
  have h₀ : e 0 2 = 0 := by simpa [five,thin] using h 0
  have h₁ : e 1 2 = 0 := by simpa [five,thin] using h 1
  have h₂ : e 2 2 = 0 := by simpa +decide [five,thin] using h 2
  have h₃ : e 3 2 = 0 := by simpa +decide [five,thin] using h 3
  have h₄ : e 4 1 = 0 ∧ e 4 2 = 0 := by simpa [five,wide] using h 4
  let f := theta d t e a.1 a.2.1
  have he : engine d t e a.1 a.2.1 = coeff d (t^2-d) 0 0 f := by
    simp [engine,scratch,drift,defect,h₀,h₁,h₂,h₃,f]
  have same (b D w : F) : f b D w = f b 0 w := by simp [f,theta,tag,h₄.1]
  refine ⟨coeff d (t^2-d) 0 0 f (digit d t) 0,fun x y => ?_⟩
  rw [gate,h₄.2,he,clean_lift χ two odd hd t f same]

theorem valid (two : (2:F) ≠ 0) (odd : ringChar F ≠ 2)
    {d : F} (hd : ¬IsSquare d) : Valid (five p) (gate d) (change d) := by
  refine ⟨by simp [five,wide],ideal two odd hd,clean two odd hd,?_⟩
  intro t e
  have k := witness_contract χ (ZMod.isPrimitive_stdAddChar p) odd hd
    (scratch d t e) (drift e) (defect e) (e 4 2) (theta d t e) (normalized d t e)
  have v := (k.lift two).phase (fun a => χ (-(digit d t * a.2.2.2)))
    (fun a => AddChar.norm_apply _ _)
  have eq : (∏ i, (five p).rate i (e i)) = if defect e ≠ 0 then 1/2 else 1 := by
    simp +decide [Fin.prod_univ_succ,five,thin,defect]
  rw [eq]
  exact v

end Switch
end
end Planar
#print axioms Planar.Switch.valid

