import AbelGives
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
open Real Postselect
open Fidelity (joint power)
variable {L I : Type} [Fintype I] [Fintype L] {d n k p : ℕ} {a b γ : ℝ}

theorem gather (g : X → ℂ) (I : Type) [Fintype I] (V : I → Type)
    [∀ i,AddCommGroup (V i)] [∀ i,Fintype (V i)] (u : ∀ i,V i → ℂ) (a : I → ℕ)
    (h : ∀ i,Gives (u i) (copies (a i) g)) :
    Gives (joint u) (copies (∑ i,a i) g) := by
  revert V a
  refine Fintype.induction_empty_option (P:=fun I (_ : Fintype I) => ∀ (V : I → Type)
    [∀ i,AddCommGroup (V i)] [∀ i,Fintype (V i)] (u : ∀ i,V i → ℂ) (a : I → ℕ),
    (∀ i,Gives (u i) (copies (a i) g)) → Gives (joint u) (copies (∑ i,a i) g)) ?_ ?_ ?_ I
  · intro I J _ e ih V _ _ u a h
    letI := Fintype.ofEquiv J e.symm
    have t := ih (fun i => V (e i)) (fun i => u (e i)) (fun i => a (e i)) (fun i => h _)
    rw [← Equiv.sum_comp e a]
    refine Gives.trans (Gives.pull (byIndex e V).symm.toAddMonoidHom ?_) t
    intro x
    obtain ⟨x,rfl⟩ := (byIndex e V).surjective x
    rw [AddEquiv.coe_toAddMonoidHom,AddEquiv.symm_apply_apply]
    exact (e.prod_comp (fun j => u j (x j))).symm
  · intro V _ _ u a h
    rw [sum_of_isEmpty]
    exact Gives.pull (0 : (Fin 0 → X) →+ (∀ i,V i)) (fun _ => by simp [joint,copies])
  · intro I _ ih V _ _ u a h
    have t := ih (fun i => V (some i)) (fun i => u (some i)) (fun i => a (some i))
      (fun _ => h _)
    letI : DecidableEq (Option I) := fun a b => Classical.propDecidable (a=b)
    rw [Fintype.sum_option]
    refine Gives.trans (Gives.pull (byOption V).symm.toAddMonoidHom ?_)
      (((h none).tensor t).trans (Gives.append _ _ _))
    intro x
    obtain ⟨x,rfl⟩ := (byOption V).surjective x
    rw [AddEquiv.coe_toAddMonoidHom,AddEquiv.symm_apply_apply,joint,Fintype.prod_option]
    rfl

def transpose (I : Type) (V : I → Type) [∀ i,AddCommGroup (V i)] (k : ℕ) :
    (Fin k → ∀ i,V i) ≃+ (∀ i,Fin k → V i) where
  toFun x i j := x j i
  invFun x j i := x i j
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable {V : I → Type} [∀ i,AddCommGroup (V i)] [∀ i,Fintype (V i)]
omit [∀ i, Fintype (V i)] in
theorem transpose_copies (u : ∀ i,V i → ℂ) (k : ℕ) (x : Fin k → ∀ i,V i) :
    copies k (joint u) x=joint (fun i => copies k (u i)) (transpose I V k x) :=
  Finset.prod_comm

theorem collect_blocks (g : X → ℂ) (u : ∀ i,V i → ℂ) (a : I → ℕ)
    (h : ∀ i,Gives (copies k (u i)) (copies (a i) g)) :
    rank (copies (∑ i,a i) g) ≤ rank (joint u)^k := by
  have h0 : Gives (copies k (joint u)) (joint fun i => copies k (u i)) := by
    apply Gives.pull (transpose I V k).symm.toAddMonoidHom
    intro y
    rw [transpose_copies,AddEquiv.coe_toAddMonoidHom,AddEquiv.apply_symm_apply]
  exact (h0.trans (gather g I (fun i => Fin k → V i) _ a h)).le.trans (rank_copies _ _)

end
end AbelPauli
#print axioms AbelPauli.gather
#print axioms AbelPauli.collect_blocks
