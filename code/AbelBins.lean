import AbelOneStep
import Stopping
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

variable {H K : AddSubgroup (Label X)}
theorem Lift.bin (l : Lift H) (iso : H ≤ perp H) (e : K ≤ H)
    (w : Dual H) (q : Dual K) (f : X → ℂ) :
    l.proj w ((l.restrict e).proj q f) =
      if w.compAddMonoidHom (AddSubgroup.inclusion e)=q then l.proj w f else 0 := by
  let r := l.restrict e
  let u := w.compAddMonoidHom (AddSubgroup.inclusion e)
  have hf : r.proj u (l.proj w f)=l.proj w f :=
    r.fixes _ _ (fun v => l.eigen w f (AddSubgroup.inclusion e v))
  have t : l.proj w (r.proj q f) = r.proj q (l.proj w f) := by
    rw [r.on_vec,map_smul,map_sum,r.on_vec]
    congr 1
    exact sum_congr rfl (fun v _ => by rw [map_smul,l.commutes _ _ (iso (e v.property))])
  rw [t]
  split
  · next k => rw [← k];exact hf
  next k =>
    conv_lhs => rhs;rw [← hf]
    exact r.proj_other _ _ (Ne.symm k)

theorem Lift.A_pure (l : Lift H) (f : X → ℂ) :
    mass f^2 * l.A (pure f) = l.A f := by
  conv_rhs => rw [← pure_same f]
  simp only [Lift.A,map_smul,mass_scale,Weyl.amp_sq,mul_pow,← mul_sum]

def Lift.sectors (l : Lift H) (f : X → ℂ) :=
  univ.filter (fun w => l.proj w f ≠ 0)

variable {p : ℕ} [Fact p.Prime]
namespace Draw
variable (hp : ∀ x:H,p • x=0)
variable (l : Lift H) (f : X → ℂ)
open PrimeFourier

def indexOf (i : Draw H) (w : Dual H) :=
  (mode hp i).symm (w.compAddMonoidHom (AddSubgroup.inclusion i.below))

variable (iso : H ≤ perp H)
include iso
theorem classified (i : Draw H) (s : ZMod p) (w : Dual H) :
    l.proj w (branch hp l f i s) =
      if indexOf hp i w=s then l.proj w f else 0 := by
  simp only [branch,l.bin iso,indexOf,Equiv.symm_apply_eq]

theorem A_sum (i : Draw H) : ∑ s : ZMod p, l.A (branch hp l f i s)=l.A f := by
  unfold Lift.A
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_eq_single (indexOf hp i w)]
  · rw [classified hp l f iso,if_pos rfl]
  · intro s _ h; rw [classified hp l f iso,if_neg (Ne.symm h)];simp [mass]
  simp

theorem A_le (i : Draw H) (s : ZMod p) :
    l.A (branch hp l f i s) ≤ l.A f := by
  exact (single_le_sum (f:=fun z => l.A (branch hp l f i z))
    (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ s)).trans_eq (A_sum hp l f iso i)

theorem principal (r : SampleSpace H p) :
    branch hp l f r.1 r.2 = f ∨ l.sectors (branch hp l f r.1 r.2) ⊂ l.sectors f := by
  by_cases eq : ∀ w,l.proj w (branch hp l f r.1 r.2)=l.proj w f
  · left; rw [← l.recovers (branch hp l f r.1 r.2)]
    simp only [eq,l.recovers]
  push Not at eq
  obtain ⟨w,ne⟩ := eq
  have e := classified hp l f iso r.1 r.2 w
  split at e
  · contradiction
  right
  refine ⟨?_,fun sub => (mem_filter.mp (sub (mem_filter.mpr
    ⟨mem_univ w,fun t => ne (e.trans t.symm)⟩))).2 e⟩
  intro a ha
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have t := (mem_filter.mp ha).2
  rw [classified hp l f iso] at t
  split at t
  · exact t
  contradiction
end Draw

end
end AbelPauli
#print axioms AbelPauli.Lift.bin
#print axioms AbelPauli.Draw.A_sum
#print axioms AbelPauli.Draw.principal
