import GaussRay
import PlanarShear
open Finset FlatAnchor CubicBound ComplexConjugate Gauss
namespace Planar
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n k : ℕ} {I : Type} [Fintype I] [DecidableEq I]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)

def leaf (e X : Label p) := component e (X 0) (X 1) (X 2)
def basis (e X : I → Label p) := ∏ i, leaf (e i) (X i)
def wave (w : (I → Label p) → ℂ) (X : I → Label p) := ∑ e, w e * basis e X
def torus (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] [DecidableEq I] :
    Phases (I → Label p) (I → Label p) 0 :=
  (Phases.flat ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar p)).power I

omit [DecidableEq I] in
theorem char_sum (f : I → F) : χ (∑ i, f i) = ∏ i, χ (f i) := by
  classical
  generalize (univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha,AddChar.map_add_eq_mul,ih]

def atom (e X : Samples p n) := χ (poly X - dot X e)

theorem undo (v : Samples p n → ℂ) (X : Samples p n) :
    (∑ e, coeff χ poly v e * atom e X) = Fintype.card (Samples p n) * v X := by
  have t (x : Samples p n) :
      (∑ e, χ (dot x e-poly x)*v x*atom e X) =
        if x=X then (Fintype.card (Samples p n):ℂ)*v X else 0 := by
    have eq (e : Samples p n) :
        χ (dot x e-poly x)*v x*atom e X =
        (conj (χ (dot X e))*χ (dot x e)) * (χ (poly X-poly x)*v x) := by
      simp only [atom,← AddChar.map_neg_eq_conj,sub_eq_add_neg,AddChar.map_add_eq_mul]
      ring
    simp only [eq,← sum_mul,orthogonal χ (ZMod.isPrimitive_stdAddChar p)]
    by_cases h : x=X <;> simp [h,Ne.symm]
  simp only [coeff,sum_mul]
  rw [sum_comm]
  simp [t]

/-- The sign is forced by using the positive Fourier character in the
addition gadget and in the coefficient map. -/
def regroup (p : ℕ) (θ : I ≃ Fin k × Fin n) :
    (I → Label p) ≃ (Fin k → Samples p n) :=
  (θ.arrowCongr (Equiv.neg (Label p))).trans
    ((Equiv.curry _ _ _).trans (Equiv.piCongrRight
      (fun _ => (Equiv.curry (Fin n) (Fin 3) (ZMod p)).symm)))

def readout (p : ℕ) (θ : I ≃ Fin k × Fin n) (X : I → Label p) (i : Fin k) :
    Samples p n := fun a => X (θ.symm (i,a.1)) a.2

omit [Fintype I] [DecidableEq I] in
theorem grouped (θ : I ≃ Fin k × Fin n) (e : I → Label p) (i : Fin k) (a : Fin n × Fin 3) :
    regroup p θ e i a = -e (θ.symm (i,a.1)) a.2 := rfl

omit [Fintype I] [DecidableEq I] in
theorem regroup_zero (p : ℕ) (θ : I ≃ Fin k × Fin n) : regroup p θ 0 = 0 := by
  funext i a
  change -(0:ZMod p) = 0
  exact neg_zero

omit [DecidableEq I] in
theorem blocks (θ : I ≃ Fin k × Fin n) (e X : I → Label p) :
    basis e X = ∏ i, atom (regroup p θ e i) (readout p θ X i) := by
  have eq (i : Fin k) : atom (regroup p θ e i) (readout p θ X i) =
      ∏ j : Fin n, leaf (e (θ.symm (i,j))) (X (θ.symm (i,j))) := by
    unfold atom poly dot
    rw [Fintype.sum_prod_type,← sum_sub_distrib,char_sum]
    apply prod_congr rfl
    intro j _
    simp only [readout,grouped,Fin.sum_univ_three,leaf,component]
    congr 1
    ring
  simp only [eq]
  rw [← Fintype.prod_prod_type (fun a => leaf (e (θ.symm a)) (X (θ.symm a)))]
  exact (Fintype.prod_equiv θ.symm _ _ (fun _ => rfl)).symm

theorem phases_group (θ : I ≃ Fin k × Fin n) (j e : I → Label p) :
    (torus p I).ch j e = ∏ i, χ (dot (regroup p θ j i) (regroup p θ e i)) := by
  change (∏ i, χ (dot (e i) (j i))) = _
  have eq (i : Fin k) : χ (dot (regroup p θ j i) (regroup p θ e i)) =
      ∏ a : Fin n, χ (dot (e (θ.symm (i,a))) (j (θ.symm (i,a)))) := by
    unfold dot
    rw [Fintype.sum_prod_type,char_sum]
    apply prod_congr rfl
    intro a _
    simp [grouped,mul_comm]
  simp only [eq]
  rw [← Fintype.prod_prod_type (fun a => χ (dot (e (θ.symm a)) (j (θ.symm a))))]
  exact (Fintype.prod_equiv θ.symm _ _ (fun _ => rfl)).symm

theorem wave_block (θ : I ≃ Fin k × Fin n) (w : (Fin k → Samples p n) → ℂ)
    (hw : w ∈ block p n k) : Form p (wave (fun e => w (regroup p θ e))) := by
  obtain ⟨c,v,hv,rfl⟩ := hw
  have eq : wave (fun e => (c • fun x : Fin k → Samples p n => ∏ i, v i (x i))
      (regroup p θ e)) = fun X => c * ∏ i, ∑ u, v i u * atom u (readout p θ X i) := by
    funext X
    rw [wave,Fintype.prod_sum (κ:=fun _ => Samples p n),mul_sum]
    apply Fintype.sum_equiv (regroup p θ)
    intro e
    simp only [Pi.smul_apply,smul_eq_mul,blocks θ,prod_mul_distrib,mul_assoc]
  rw [eq]
  apply (Form.const _ _).mul
  apply Form.prod
  intro i _
  obtain ⟨u,hu,eu⟩ := hv i
  have form : Form p u := by
    rcases hu with rfl|hu
    · exact Form.const _ 0
    exact Form.of_stabilizer hu
  simp only [← eu,undo]
  exact (Form.const _ _).mul (form.pull (a:=fun X => readout p θ X i)
    (by intro x y; funext a; simp [readout]))

theorem wave_twist (odd : (2:F) ≠ 0) (θ : I ≃ Fin k × Fin n) (j : I → Label p)
    (w : (Fin k → Samples p n) → ℂ) (hw : w ∈ block p n k) :
    Form p (wave (fun e => (torus p I).ch j e*w (regroup p θ e))) := by
  let u := regroup p θ j
  let z (x : Fin k → Samples p n) := (∏ i, χ (dot (u i) (x i))) * w x
  have hz : z ∈ block p n k := by
    obtain ⟨c,v,hv,rfl⟩ := hw
    refine ⟨c,fun i x => χ (dot (u i) x)*v i x,?_,?_⟩
    · intro i
      obtain ⟨a,ha,ea⟩ := hv i
      exact ⟨_,preserves odd (u i) a ha,by rw [action,ea]; rfl⟩
    · funext x
      simp only [z,Pi.smul_apply,smul_eq_mul,prod_mul_distrib]
      ring
  simp only [phases_group θ]
  exact wave_block θ z hz
end
end Planar
#print axioms Planar.wave_twist
