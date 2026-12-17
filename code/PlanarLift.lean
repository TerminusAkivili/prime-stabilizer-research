import PlanarPools
open Finset Coherent RankTransfer
open scoped BigOperators
namespace Planar
noncomputable section
variable {F Z : Type} [Field F] [DecidableEq F] [Fintype F] [Fintype Z]

def sumD (x : Pair F) := x.1 + x.2
def difD (x : Pair F) := x.1 - x.2
def encodeSD (x : Pair F) := (sumD x,difD x)

omit [Fintype F] [DecidableEq F] in
def coords (two : (2:F) ≠ 0) : Equiv.Perm (Pair F) where
  toFun := encodeSD
  invFun z := ((z.1+z.2)/2,(z.1-z.2)/2)
  left_inv x := by
    apply Prod.ext <;> dsimp [encodeSD,sumD,difD] <;> field_simp <;> ring
  right_inv y := by
    apply Prod.ext <;> dsimp [encodeSD,sumD,difD] <;> field_simp <;> ring

def liftK (V : Kernel F) (x z : Pair F) :=
  if sumD x=sumD z then V (difD x) (difD z) else 0

omit [DecidableEq F] in
theorem mass_split (two : (2:F) ≠ 0) (v : Pair F → ℂ) :
    mass v = ∑ s, mass (fun D => v ((coords two).symm (s,D))) := by
  rw [mass,← Equiv.sum_comp (coords two).symm (fun x => ‖v x‖^2),Fintype.sum_prod_type]
  rfl

theorem apply_split (two : (2:F) ≠ 0) (V : Kernel F) (v : Pair F → ℂ) (s E : F) :
    applyK (liftK V) v ((coords two).symm (s,E)) =
    applyK V (fun D => v ((coords two).symm (s,D))) E := by
  have code (s D : F) : encodeSD ((coords two).symm (s,D)) = (s,D) :=
    (coords two).apply_symm_apply _
  have fst (s D : F) : sumD ((coords two).symm (s,D)) = s := congrArg Prod.fst (code s D)
  have snd (s D : F) : difD ((coords two).symm (s,D)) = D := congrArg Prod.snd (code s D)
  rw [applyK,← Equiv.sum_comp (coords two).symm,Fintype.sum_prod_type,sum_eq_single s]
  · simp [liftK,fst,snd,applyK]
  · intro t _ ht
    simp [liftK,fst,ht.symm]
  · simp

theorem Contract.lift {V : Z → Kernel F} {r : ℝ} (h : Contract V r)
    (two : (2:F) ≠ 0) : Contract (fun z => liftK (V z)) r := by
  intro v
  rw [mass_split two v,Finset.mul_sum]
  have step (z : Z) := mass_split two (applyK (liftK (V z)) v)
  simp only [step,apply_split,expect_sum_comm]
  exact sum_le_sum (fun _ _ => h _)

omit [Field F] [DecidableEq F] in
theorem Contract.phase {V : Z → Kernel F} {r : ℝ} (h : Contract V r)
    (a : Z → ℂ) (ha : ∀ z, ‖a z‖ = 1) :
    Contract (fun z x y => a z*V z x y) r := by
  intro v
  have eq (z : Z) :
      applyK (fun x y => a z*V z x y) v = a z • applyK (V z) v := by
    funext x
    simp [applyK,mul_assoc,Finset.mul_sum]
  simp only [eq,Amplification.times,ha,one_pow,one_mul]
  exact h v

def witnessK (χ : AddChar F ℂ) (e : F) (c : F → F → ℂ) (ν μ E D : F) :=
  ∑ b, χ (b*μ) * (χ ((D-(1-2*b)*E)*ν) *
    (if E=(1-2*b)*D+e then c b D else 0))

theorem apply_witness (χ : AddChar F ℂ) (e : F) (c : F → F → ℂ)
    (ν μ : F) (v : F → ℂ) (E : F) :
    applyK (witnessK χ e c ν μ) v E = branch χ e c v E μ ν := by
  simp only [applyK,witnessK,branch,sum_mul]
  rw [sum_comm]
  simp only [mul_sum,mul_assoc,ite_mul,zero_mul]

abbrev Choices (F : Type) [Field F] := Fˣ × Fˣ × F × F

theorem witness_contract (χ : AddChar F ℂ) (prim : χ.IsPrimitive)
    (odd : ringChar F ≠ 2) {d : F} (hd : ¬IsSquare d)
    (z δ ε e : F) (θ : Fˣ → Fˣ → F → F → F → ℂ)
    (hθ : ∀ u v b D w, ‖θ u v b D w‖ ≤ 1) :
    Contract (fun a : Choices F => witnessK χ e
      (coeff d z (a.1.val*δ) (a.2.1.val*ε) (θ a.1 a.2.1)) a.2.2.1 a.2.2.2)
      (if ε ≠ 0 then 1/2 else 1) := by
  intro x
  let g (u v : Fˣ) (ν μ : F) := mass (applyK
    (witnessK χ e (coeff d z (u.val*δ) (v.val*ε) (θ u v)) ν μ) x)
  have h (u v : Fˣ) :
      (𝔼 ν, 𝔼 μ, g u v ν μ) ≤
        (RootMoments.count d z (u.val*δ) (v.val*ε):ℝ)/4 * mass x := by
    simp only [g,mass,apply_witness]
    exact before_avg χ prim _ _ _ _ e _ (hθ u v) x
  have joint : (𝔼 a : Choices F, g a.1 a.2.1 a.2.2.1 a.2.2.2) =
      𝔼 u, 𝔼 v, 𝔼 ν, 𝔼 μ, g u v ν μ := by
    rw [avg_pair]
    apply expect_congr rfl
    intro u _
    rw [avg_pair]
    apply expect_congr rfl
    intro v _
    rw [avg_pair]
  change (𝔼 a : Choices F, g a.1 a.2.1 a.2.2.1 a.2.2.2) ≤ _
  rw [joint]
  have e1 := expect_le_expect (s:=univ) (fun u _ =>
    expect_le_expect (s:=univ) (fun v _ => h u v))
  refine e1.trans ?_
  simp only [← expect_mul]
  exact mul_le_mul_of_nonneg_right (paid_count odd hd z δ ε) (mass_nonneg x)

end
end Planar
#print axioms Planar.witness_contract

