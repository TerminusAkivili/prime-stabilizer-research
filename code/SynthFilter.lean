import SynthSchedule
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
    [AddCommGroup Z] [Fintype Z] {f g : X → ℂ} {A : Op X Y} {B : Op Y Z}
    {u : Label X}

open Postselect
open Fidelity (joint)
def Draws (p n : ℕ) [Fact p.Prime] {X : Type} (A : Op (Fin n → X) (Triple p)) :=
  ∀ v,∃ c : ℂ,A (copies n v)=c • Planar.cubicUnit p

omit [Fintype X] [Fact p.Prime] in
theorem multi (e : Elementary p X) (I : Type) : Elementary p (I → X) :=
  fun _ => funext fun _ => e _

theorem one_site (e : Elementary p X) (h : mass f=1) (g : ¬Ray f) :
    ∃ A : Op X (ZMod p),Safe A ∧ A f≠0 ∧ ¬Ray (A f) := by
  obtain ⟨M,k,v⟩ := one_copy_full X
  obtain ⟨i,a,_,b⟩ := v f h g
  obtain ⟨n,t⟩ := axes e
  obtain ⟨d,s⟩ := k i
  rw [t] at d
  have u : (M.prime i).val=p := (Nat.prime_dvd_prime_iff_eq (M.prime i).property
    (Fact.out:p.Prime)).mp ((M.prime i).property.dvd_of_dvd_pow d)
  have z : M.branch i f≠0 := fun w => a.ne' ((mass_zero _).mpr w)
  subst p
  exact ⟨_,s,z,b⟩

def tensorPower {I J : Type} [Fintype I] (A : Op I J) (n : ℕ) :
    Op (Fin n → I) (Fin n → J) :=
  together (V:=fun _ : Fin n => I) (W:=fun _ => J) (fun _ => A)

omit [AddCommGroup X] [AddCommGroup Y] [Fintype Y] in
theorem power_at (A : Op X Y) (n : ℕ) (f : X → ℂ) :
    tensorPower A n (copies n f)=copies n (A f) :=
  together_on (V:=fun _ : Fin n => X) (W:=fun _ => Y) (fun _ => A) (fun _ => f)

set_option maxHeartbeats 850000 in
theorem power_safe (h : Safe A) (n : ℕ) : Safe (tensorPower A n) :=
  together_safe (V:=fun _ : Fin n => X) (W:=fun _ => Y) (fun _ => A) (fun _ => h)

theorem distill (e : Elementary p X) (h : mass f=1) (g : ¬Ray f) :
    ∃ A : Op (Fin (unitsNeeded p) → X) (Triple p),
      Safe A ∧ Draws p (unitsNeeded p) A ∧ A (copies (unitsNeeded p) f)≠0 := by
  obtain ⟨A,d,u,v⟩ := one_site e h g
  obtain ⟨B,k,w⟩ := prime_filter p u v
  refine ⟨B.comp (tensorPower A _),k.safe.comp (power_safe d _),fun x => ?_,?_⟩
  · rw [LinearMap.comp_apply,power_at];exact k.exactOn _
  rw [LinearMap.comp_apply,power_at];exact w

theorem coded (e : Elementary p X) (h : Ray f) :
    ∃ d : X → Option (Fin (period p)),∃ c : ℂ,c≠0 ∧
      ∀ i,f i=c*(d i).elim 0 (fun j => root p^j.val) := by
  obtain ⟨x,u⟩ : ∃ x,f x≠0 := by by_contra! k;exact h.1 (funext k)
  have t (i : X) : ∃ d : Option (Fin (period p)),f i=f x*d.elim 0 (fun j => root p^j.val) := by
    by_cases v : f i=0
    · exact ⟨none,by simp [v]⟩
    obtain ⟨j,b,q⟩ := root_order (ratio_root e h u v)
    exact ⟨some ⟨j,b⟩,by simp [q,mul_div_cancel₀ _ u]⟩
  choose d r using t;exact ⟨d,_,u,r⟩

end
end Synthesis
#print axioms Synthesis.one_site
#print axioms Synthesis.distill
#print axioms Synthesis.coded
