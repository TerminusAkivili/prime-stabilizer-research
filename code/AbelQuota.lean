import AbelGather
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

theorem heralded_unit (hd : 2≤d) (h : ∀ x:X,d • x=0) (hf : mass f=1) (nr : ¬Ray f) :
    ∃ q : Divisor d,Gives (copies (unitsNeeded q.val) f) (Planar.cubicUnit q.val) := by
  obtain ⟨H,ne⟩ := has_herald h (mt (mass_zero _).mpr (hf ▸ one_ne_zero)) nr
  obtain ⟨c,e⟩ := H.correct f
  have hc : c≠0 := fun z => ne (by rw [e,z,zero_smul])
  let q : Divisor d := ⟨H.p,Nat.mem_primeFactors.mpr
    ⟨H.prime.out,H.divisor,by omega⟩⟩
  refine ⟨q,c⁻¹ • H.map,H.safe.scale _,?_⟩
  change c⁻¹ • H.map (copies (unitsNeeded H.p) f)=Planar.cubicUnit H.p
  rw [e,inv_smul_smul₀ hc]

theorem quota (hd : 2≤d) (h : ∀ x:X,d • x=0) (hf : mass f=1) :
    ∃ a : Divisor d → ℕ, (∑ q,a q) = (if Ray f then 0 else 1) ∧
    ∀ q,Gives (copies (unitsNeeded q.val) f) (copies (a q) (Planar.cubicUnit q.val)) := by
  have zero (q : Divisor d) :
      Gives (copies (unitsNeeded q.val) f) (copies 0 (Planar.cubicUnit q.val)) := by
    refine Gives.scalar (mt (mass_zero _).mpr ?_) _ (fun x => by simp [copies])
    rw [mass_copies,hf,one_pow];exact one_ne_zero
  by_cases r : Ray f
  · exact ⟨fun _ => 0,by simp [r],zero⟩
  obtain ⟨q,s⟩ := heralded_unit hd h hf r
  refine ⟨fun j => if j=q then 1 else 0,by simp [r],?_⟩
  intro i
  let P (n : ℕ) := Gives (copies (unitsNeeded i.val) f) (copies n (Planar.cubicUnit i.val))
  change P (if i=q then 1 else 0)
  by_cases e : i=q
  · rw [if_pos e]
    subst i
    exact s.trans Gives.as_one
  rw [if_neg e];exact zero i

variable {V : I → Type} [∀ i,AddCommGroup (V i)] [∀ i,Fintype (V i)]
def nonfree (u : ∀ i,V i → ℂ) := (univ.filter fun i => ¬Ray (u i)).card

theorem exact_count (hd : 2≤d) (h : ∀ i,∀ x:V i,d • x=0)
    (u : ∀ i,V i → ℂ) (hu : ∀ i,mass (u i)=1) :
    ∃ q : Divisor d, ∃ n : ℕ, nonfree u ≤ parts d*n ∧
      rank (copies n (Planar.cubicUnit q.val)) ≤ rank (joint u)^unitsNeeded q.val := by
  choose a ha e using fun i => quota hd (h i) (hu i)
  obtain ⟨q,b⟩ := common_prime hd (fun q => ∑ i,a i q)
  refine ⟨q,∑ i,a i q,?_,collect_blocks _ u _ (fun i => e i q)⟩
  apply le_trans _ b
  rw [sum_comm]
  simp only [ha]
  unfold nonfree
  simp only [← ite_not (Ray _),sum_boole,Nat.cast_id]
  exact le_rfl

end
end AbelPauli
#print axioms AbelPauli.heralded_unit
#print axioms AbelPauli.exact_count
