import FidelityGate

/- Arbitrarily many factors, including different register sizes. -/
open Finset RankTransfer RegisterPath ComplexConjugate
open scoped Classical
namespace Fidelity
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Fintype X] [Fintype Y] [Fintype Z]
    {f : X → ℂ} {g : Y → ℂ} {a b δ : ℝ}

omit [Fintype X] [Fintype Y] in
theorem aff_symm {e : X ≃ Y} (h : Gauss.Aff e) : Gauss.Aff e.symm := by
  intro x y
  apply e.injective
  rw [e.apply_symm_apply,h.sub,h,e.apply_symm_apply,e.apply_symm_apply,e.apply_symm_apply]
  abel

theorem Good.pull (hf : Good p δ f a) (e : Y ≃ X) (ha : Gauss.Aff e)
    (he : ∀ y, g y = f (e y)) : Good p δ g a :=
  hf.move e.symm (aff_symm ha) (fun x => by rw [he,e.apply_symm_apply])

def joint {I : Type} [Fintype I] {V : I → Type} (u : ∀ i, V i → ℂ)
    (x : ∀ i, V i) := ∏ i, u i (x i)

theorem Good.joint_bound (I : Type) [Fintype I] (V : I → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Fintype (V i)]
    (u : ∀ i, V i → ℂ) (r : I → ℝ) (h : ∀ i, Good p δ (u i) (r i)) :
    Good p δ (joint u) (∏ i, r i) := by
  revert V r
  refine Fintype.induction_empty_option (P:=fun I (_ : Fintype I) => ∀ (V : I → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Fintype (V i)] (u : ∀ i, V i → ℂ) (r : I → ℝ),
    (∀ i, Good p δ (u i) (r i)) → Good p δ (joint u) (∏ i, r i)) ?_ ?_ ?_ I
  · intro I J _ e ih V _ _ u r h
    letI := Fintype.ofEquiv J e.symm
    have ht := ih (fun i => V (e i)) (fun i => u (e i)) (fun i => r (e i)) (fun i => h (e i))
    rw [← Equiv.prod_comp e r]
    refine ht.pull (Equiv.piCongrLeft V e).symm (by
      intro x y; funext i; simp) (fun x => ?_)
    exact (Equiv.prod_comp e (fun j => u j (x j))).symm
  · intro V _ _ u r h
    have hm : mass (joint u)=1 := by simp [mass,joint]
    simpa only [hm,Fintype.prod_empty] using Good.trivial p δ (joint u)
  · intro I _ ih V _ _ u r h
    have ht := ih (fun i => V (some i)) (fun i => u (some i)) (fun i => r (some i))
      (fun i => h (some i))
    rw [Fintype.prod_option]
    letI : DecidableEq (Option I) := fun a b => Classical.propDecidable (a=b)
    exact ((h none).tensor ht).pull Equiv.piOptionEquivProd
      (by intro x y; apply Prod.ext; · simp
          funext i; simp)
      (fun x => by rw [joint,Fintype.prod_option]; rfl)

def power (I : Type) [Fintype I] {X : Type} (f : X → ℂ) (x : I → X) :=
  ∏ i, f (x i)

theorem Good.power_bound (hf : Good p δ f a) (I : Type) [Fintype I] :
    Good p δ (power I f) (a ^ Fintype.card I) := by
  simpa only [prod_const,card_univ] using
    Good.joint_bound I (fun _ => X) (fun _ => f) (fun _ => a) (fun _ => hf)

omit [AddCommGroup X] in
theorem mass_power (I : Type) [Fintype I] (f : X → ℂ) :
    mass (power I f) = mass f ^ Fintype.card I := by
  simp only [mass,power,norm_prod,← Finset.prod_pow]
  have h := Fintype.prod_sum (κ:=fun _ : I => X) (fun _ x => ‖f x‖^2)
  rw [← h,prod_const,card_univ]

def Stable (p : ℕ) [Fact p.Prime] (δ : ℝ) {X : Type} [AddCommGroup X] [Fintype X]
    (f : X → ℂ) (r : ℝ) := 0 ≤ r ∧ ∃ D : ℝ, 0 < D ∧
  ∀ (I : Type) [Fintype I], Good p δ (power I f) (D*r^Fintype.card I)

theorem Good.stable (hf : Good p δ f a) : Stable p δ f a :=
  ⟨hf.1,1,one_pos,fun I _ => by rw [one_mul]; exact hf.power_bound _⟩

theorem Stable.trivial (p : ℕ) [Fact p.Prime] (δ : ℝ) (f : X → ℂ) :
    Stable p δ f (mass f) := (Good.trivial _ _ _).stable

theorem Stable.mono (hf : Stable p δ f a) (h : a ≤ b) : Stable p δ f b := by
  obtain ⟨ha,D,hD,k⟩ := hf
  exact ⟨ha.trans h,D,hD,fun I _ => (k I).mono
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha h _) hD.le)⟩

theorem Stable.pull (hf : Stable p δ f a) (e : Y ≃ X) (ha : Gauss.Aff e)
    (he : ∀ y, g y = f (e y)) : Stable p δ g a := by
  obtain ⟨ha',D,hD,k⟩ := hf
  refine ⟨ha',D,hD,?_⟩
  intro I _
  exact (k I).pull ((Equiv.refl I).arrowCongr e)
    (by intro x y; funext i; simp [ha _ _]) (by intro y; simp [power,he])

theorem Stable.scale (hf : Stable p δ f a) (c : ℂ) : Stable p δ (c • f) (‖c‖^2*a) := by
  obtain ⟨ha,D,hD,k⟩ := hf
  refine ⟨mul_nonneg (sq_nonneg _) ha,D,hD,?_⟩
  intro I _
  have e : power I (c • f) = (c ^ Fintype.card I) • power I f := by
    funext x; simp [power,Finset.prod_mul_distrib]
  rw [e,mul_pow,mul_left_comm,← pow_mul,mul_comm 2, pow_mul,← norm_pow]
  exact (k I).scale _

theorem Stable.joint_bound {I : Type} [Fintype I] {V : I → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Fintype (V i)]
    {u : ∀ i, V i → ℂ} {r : I → ℝ} (h : ∀ i, Stable p δ (u i) (r i)) :
    Stable p δ (joint u) (∏ i, r i) := by
  choose D hD k using fun i => (h i).2
  refine ⟨prod_nonneg (fun i _ => (h i).1),∏ i, D i,prod_pos (fun i _ => hD i),?_⟩
  intro R _
  have t := Good.joint_bound I (fun i => R → V i) _ _ (fun i => k i R)
  rw [Finset.prod_mul_distrib,Finset.prod_pow] at t
  let e : (R → ∀ i, V i) ≃ (∀ i, R → V i) :=
    ⟨fun x i j => x j i,fun x j i => x i j,fun _ => rfl,fun _ => rfl⟩
  refine t.pull e (by intro x y; funext i j; simp [e]) (fun x => ?_)
  exact Finset.prod_comm

end
end Fidelity
#print axioms Fidelity.Stable.joint_bound
