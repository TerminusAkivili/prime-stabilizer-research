import AbelBatch
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Real
open Fidelity (joint power)
open Yields
variable {d : ℕ} {γ : ℝ} {I J : Type}
    {V : J → Type} [∀ j,AddCommGroup (V j)]

def regroupEquiv (s : I → J) (V : J → Type) [∀ j,AddCommGroup (V j)] :
    (∀ i,V (s i)) ≃+ (∀ j, {i // s i=j} → V j) where
  toFun x _ i := i.property ▸ x i.val
  invFun y i := y (s i) ⟨i,rfl⟩
  left_inv _ := rfl
  right_inv y := by
    funext j i
    rcases i with ⟨i,rfl⟩
    rfl
  map_add' x y := by
    funext j i
    rcases i with ⟨i,rfl⟩
    rfl

variable [Fintype I] [Fintype J] [∀ j,Fintype (V j)]

omit [∀ j,Fintype (V j)] in
theorem regroup_eq (s : I → J) (f : ∀ j,V j → ℂ) (x : ∀ i,V (s i)) :
    joint (fun i => f (s i)) x =
      joint (fun j => power {i // s i=j} (f j)) (regroupEquiv s V x) := by
  rw [joint,← Fintype.prod_fiberwise s (fun i => f (s i) (x i))]
  refine prod_congr rfl (fun j _ => prod_congr rfl (fun i _ => ?_))
  rcases i with ⟨i,rfl⟩
  rfl

theorem count_sum (s : I → J) : (∑ j,Fintype.card {i // s i=j}) = Fintype.card I := by
  simpa using Fintype.sum_fiberwise s (fun _ => (1:ℕ))

theorem Can.group (s : I → J) (f : ∀ j,V j → ℂ) (u : ∀ j, mass (f j)=1)
    (m : J → ℝ) (k : J → ℕ) (h : ∀ j, Can d γ (RankTransfer.copies (k j) (f j)) (k j) (m j)) :
    Can d γ (joint (fun i => f (s i))) (Fintype.card I)
      (∏ j,m j^(Fintype.card {i // s i=j}/k j)) := by
  have t := Can.stack (d:=d) (γ:=γ) J (fun j => {i // s i=j} → V j)
    (fun j => power {i // s i=j} (f j)) (fun j => Fintype.card {i // s i=j})
    (fun j => m j^(Fintype.card {i // s i=j}/k j))
    (fun j => by convert (h j).groups (u j) {i // s i=j} using 1)
  rw [count_sum] at t
  exact t.pull (regroupEquiv s V) (regroup_eq s f)

def pure {X : Type} [AddCommGroup X] [Fintype X] (f : X → ℂ) :=
  if f=0 then Classical.choose (some_ray X) else Weyl.normalize f

theorem pure_mass (f : X → ℂ) : mass (pure f)=1 := by
  unfold pure;split
  · exact (Classical.choose_spec (some_ray X)).2
  · rename_i h;exact Weyl.unit h

theorem pure_same (f : X → ℂ) : Weyl.amplitude f • pure f=f := by
  by_cases h : f=0
  · have a : Weyl.amplitude f=0 := norm_eq_zero.mp
      (by nlinarith [Weyl.amp_sq f,(mass_zero f).mpr h])
    rw [a,zero_smul,h]
  simpa only [pure,if_neg h] using Weyl.restore f

theorem Can.purify {n : ℕ} {m : ℝ} (f : ∀ j,V j → ℂ)
    (h : Can d γ (joint fun j => pure (f j)) n m) :
    Can d γ (joint f) n ((∏ j, mass (f j))*m) := by
  have e : (∏ j,Weyl.amplitude (f j)) • joint (fun j => pure (f j))=joint f := by
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,joint,← prod_mul_distrib]
    exact prod_congr rfl fun j _ => congrFun (pure_same (f j)) (x j)
  have k := h.scale (∏ j,Weyl.amplitude (f j))
  rwa [e,norm_prod,← prod_pow,show (∏ j, ‖Weyl.amplitude (f j)‖^2) = ∏ j,mass (f j) from
    prod_congr rfl fun _ _ => Weyl.amp_sq _] at k

end
end AbelPauli
#print axioms AbelPauli.Can.group
#print axioms AbelPauli.Can.purify
