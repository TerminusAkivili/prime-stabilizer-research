import AbelRate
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
open Fidelity (joint power mass_power)
variable {d : ℕ} {γ : ℝ} {n k : ℕ} {a b : ℝ}

theorem Can.stack (I : Type) [Fintype I] (V : I → Type)
    [∀ i,AddCommGroup (V i)] [∀ i,Fintype (V i)] (u : ∀ i,V i → ℂ) (k : I → ℕ) (m : I → ℝ)
    (h : ∀ i,Can d γ (u i) (k i) (m i)) : Can d γ (joint u) (∑ i,k i) (∏ i,m i) := by
  revert V k m
  refine Fintype.induction_empty_option (P:=fun I (_ : Fintype I) => ∀ (V : I → Type)
    [∀ i,AddCommGroup (V i)] [∀ i,Fintype (V i)] (u : ∀ i,V i → ℂ) (k : I → ℕ) (m : I → ℝ),
    (∀ i,Can d γ (u i) (k i) (m i)) → Can d γ (joint u) (∑ i,k i) (∏ i,m i)) ?_ ?_ ?_ I
  · intro I J _ e ih V _ _ u k m h
    letI := Fintype.ofEquiv J e.symm
    have t := ih (fun i => V (e i)) (fun i => u (e i)) (fun i => k (e i))
      (fun i => m (e i)) (fun i => h (e i))
    rw [← Equiv.sum_comp e k,← Equiv.prod_comp e m]
    exact t.pull (byIndex e V) (fun x => (Equiv.prod_comp e (fun j => u j (x j))).symm)
  · intro V _ _ u k m h
    simpa [mass,joint] using (Can.discard (d:=d) (γ:=γ) (joint u) (∑ i,k i))
  · intro I _ ih V _ _ u k m h
    have t := ih (fun i => V (some i)) (fun i => u (some i)) (fun i => k (some i))
      (fun i => m (some i)) (fun i => h (some i))
    rw [Fintype.prod_option,Fintype.sum_option]
    letI : DecidableEq (Option I) := fun a b => Classical.propDecidable (a=b)
    exact ((h none).tensor t).pull (v:=joint u) (byOption V) (fun x => by rw [joint,Fintype.prod_option];rfl)

theorem Can.copies (h : Can d γ f n a) (r : ℕ) :
    Can d γ (RankTransfer.copies r f) (r*n) (a^r) := by
  have q := Can.stack (Fin r) (fun _ => X) (fun _ => f) (fun _ => n) (fun _ => a) fun _ => h
  simp only [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,prod_const] at q
  convert q using 1

theorem Can.flatten {k' : ℕ} (h : Can d γ (RankTransfer.copies n (RankTransfer.copies k f)) k' a) :
    Can d γ (RankTransfer.copies (k*n) f) k' a := by
  let e : (Fin n × Fin k) ≃ Fin (k*n) := Fintype.equivOfCardEq (by simp [mul_comm])
  let r : (Fin (k*n) → X) ≃+ (Fin n → Fin k → X) :=
    { (e.symm.arrowCongr (Equiv.refl X)).trans (Equiv.curry _ _ X) with
      map_add' := fun _ _ => rfl }
  apply h.pull r
  intro x
  rw [RankTransfer.copies,← Equiv.prod_comp e (fun i => f (x i)),Fintype.prod_prod_type]
  rfl

theorem Can.groups (h : Can d γ (RankTransfer.copies k f) k a) (hf : mass f=1)
    (I : Type) [Fintype I] : Can d γ (power I f) (Fintype.card I) (a^(Fintype.card I/k)) := by
  let m := Fintype.card I / k
  let t := Fintype.card I % k
  have e : k*m+t=Fintype.card I := Nat.div_add_mod _ _
  let U := (Fin m × Fin k) ⊕ Fin t
  let w : U ≃ I := Fintype.equivOfCardEq (by
    simp only [U,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    rwa [mul_comm])
  let r : (I → X) ≃+ (Fin m → Fin k → X) × (Fin t → X) :=
    { (w.symm.arrowCongr (Equiv.refl X)).trans
        ((Equiv.sumArrowEquivProdArrow _ _ _).trans
          ((Equiv.curry _ _ X).prodCongr (Equiv.refl _))) with
      map_add' := fun _ _ => rfl }
  have q := (h.copies m).tensor (Can.discard (d:=d) (γ:=γ) (RankTransfer.copies t f) t)
  rw [mass_copies,hf,one_pow,mul_one,mul_comm m k,e] at q
  apply q.pull r
  intro x
  rw [power,← Equiv.prod_comp w (fun i => f (x i)),Fintype.prod_sum_type,Fintype.prod_prod_type]
  rfl

theorem Can.one (h : Can d γ f n a) : Can d γ (RankTransfer.copies 1 f) n a := by
  simpa using h.copies 1

end
end AbelPauli
#print axioms AbelPauli.Can.flatten
#print axioms AbelPauli.Can.groups
