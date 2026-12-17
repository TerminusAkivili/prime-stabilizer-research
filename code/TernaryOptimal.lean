import TernaryPreset

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

open AbelPauli RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {k h : Fin r → V n} {s t : W r} {v x z : V n} {f g : W n → ℂ}
    {K : AddSubgroup (Label (W n))}

variable {D : Objective n} {ok : Op (W n) (W 1) → Prop}

theorem follow (a : Good k) (b : Ahead k v) (s : W r) {u : F → (W n → ℂ) → ℝ}
    (g : ∀ c,Run 3 ok (sector (a.next b) (sn s c)).proj (u c)) :
    Run 3 ok (sector a s).proj (fun f => ∑ c,u c f) := by
  let p := fun c => signMap (a.next b) (sn s c)
  have j : Function.Injective p := by
    intro y z h
    simpa using congrFun ((sign_bij (a.next b)).1 h) (Fin.last r)
  refine Run.choose (.measure (standard (a.next b))) _ p j u ?_
  intro c
  have e : ((standard (a.next b)).proj (p c)).comp (sector a s).proj=
      (sector (a.next b) (sn s c)).proj := by
    unfold p;rw [← sector_proj];exact LinearMap.ext (extend_check a b s c)
  rw [e];exact g c

theorem Calibrated.feedbackLower (c : Calibrated D f ok) (a : Good k)
    (m : n=r+d+1) (s : W r) :
    ∃ u,Run 3 ok (sector a s).proj u ∧ chance n (D.adaptive d k s)≤u f := by
  induction d generalizing r with
  | zero =>
    rw [Objective.adaptive]
    rcases c.lower a (by omega) s with h|⟨q,h⟩
    · exact ⟨0,.quit _,h.le⟩
    exact ⟨_,Decodable.finish (s:=sector a s) (a.schedule (by omega)) q,h.le⟩
  | succ d ih =>
    rw [Objective.adaptive]
    obtain ⟨v,b,e⟩ := exists_mem_eq_sup (menu k) (a.room (by omega))
      (fun v => ∑ y : F,D.adaptive d (sn k v) (sn s y))
    rw [e,chance_sum]
    choose u p w using fun y => ih (a.next (in_menu.mp b)) (by omega) (sn s y)
    exact ⟨_,follow a (in_menu.mp b) s p,sum_le_sum fun i _ => w i⟩

def fixedChances (ok : Op (W n) (W 1) → Prop) (f : W n → ℂ) : Set ℝ :=
  {z | ∃ u,Static 3 ok u ∧ u f=z}
def adaptiveChances (ok : Op (W n) (W 1) → Prop) (f : W n → ℂ) : Set ℝ :=
  {z | ∃ u,Adaptive 3 ok u ∧ u f=z}

theorem Calibrated.optimal (c : Calibrated D f ok) (k : Fin 0 → V n) (l : 1≤n) :
    IsGreatest (fixedChances ok f) (chance n (D.fixed (n-1) k)) ∧
    IsGreatest (adaptiveChances ok f) (chance n (D.adaptive (n-1) k 0)) := by
  have a := start_good k
  have e := start_group k
  have m : n=0+(n-1)+1 := by omega
  have b : budget D (sector a 0) (chance n (D.adaptive (n-1) k 0)) :=
    ⟨_,_,_,_,a,m,rfl,rfl⟩
  have z : (sector a 0).group=⊥ := e
  have upper {u} (h : Adaptive 3 ok u) := c.barrier.bound h b z
  obtain ⟨u,g,w⟩ := c.staticLower a m
  obtain ⟨v,h,j⟩ := c.feedbackLower a m 0
  rw [Code.empty z] at h
  refine ⟨⟨⟨u,g,le_antisymm (c.staticUpper g a m e) w⟩,?_⟩,
    ⟨⟨v,h,le_antisymm (upper h) j⟩,?_⟩⟩
  · rintro _ ⟨_,p,rfl⟩;exact c.staticUpper p a m e
  · rintro _ ⟨_,p,rfl⟩;exact upper p

end

end Ternary
#print axioms Ternary.Calibrated.optimal
