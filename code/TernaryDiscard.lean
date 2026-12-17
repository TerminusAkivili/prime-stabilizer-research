import TernaryList
import AbelUnseen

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

variable {y y' : Q → ℂ} {m : ℤ} {A : Op (W n) Q} {a : Good k} {p : L}

def coarse (n : ℕ) (q : Aim) (A : Op (W n) Q) :=
  ∃ y,wanted q y ∧ Hidden (A (strange n)) y

theorem erase (n : ℕ) (q : Aim) : Erases {strange n} (coarse n q) (task n q) := by
  rintro G ⟨y,w,t⟩
  rcases t.orbit (wanted.eqt w).1 with e|e
  · exact .inl (by simpa using e)
  exact .inr (wanted_extend w e)

theorem include_task (n : ℕ) (q : Aim) (G : Op (W n) Q) (h : task n q G) : coarse n q G :=
  ⟨_,h,Hidden.self _⟩

theorem vacuum (q : Aim) :
    IsGreatest (fixedChances (task 0 q) (strange 0)) 0 ∧
    IsGreatest (adaptiveChances (task 0 q) (strange 0)) 0 := by
  have e : Elementary 3 (W 0 × Q) := fun x => Prod.ext (elementary 0 x.1) (elementary 1 x.2)
  obtain ⟨E⟩ := e.equiv (elementary 1) (by simp [Q])
  have s : Static 3 (task 0 q) 0 := Branch.none
    ((Branch.turn 3 (.rename E)).comp ((Schedule.prep _ (ray_point (0:Q))
       (by simp [mass,point,apply_ite norm,ite_pow]) (elementary 1)).single ()))
  have upper {u} (h : Adaptive 3 (task 0 q) u) : u (strange 0)≤0 := by
    refine (Run.thin h (Branch.ident 3 _).safe (calibrated 0 q).clear ?_ _).le
    rw [cardW,show Fintype.card Q=3 by simp [Q]]
    have := Fintype.card_pos (α:=checks (LinearMap.id : Op (W 0) (W 0)))
    omega
  exact ⟨⟨⟨_,s,rfl⟩,by rintro _ ⟨_,k,rfl⟩;exact upper k.adaptive⟩,
    ⟨⟨_,s.adaptive,rfl⟩,by rintro _ ⟨_,k,rfl⟩;exact upper k⟩⟩

theorem all_n (hi : n≤6) (q : Aim) :
    IsGreatest (fixedChances (task n q) (strange n)) (fixedTable n q) ∧
    IsGreatest (adaptiveChances (task n q) (strange n)) (adaptiveTable n q) := by
  by_cases h : 1≤n
  · exact strange_optimal h hi q
  rw [show n=0 by omega]
  cases q <;> exact vacuum _

theorem coarse_optimal (hi : n≤6) (q : Aim) :
    IsGreatest (fixedChances (coarse n q) (strange n)) (fixedTable n q) ∧
    IsGreatest (adaptiveChances (coarse n q) (strange n)) (adaptiveTable n q) := by
  obtain ⟨⟨⟨u,s,e⟩,b⟩,⟨⟨v,t,g⟩,c⟩⟩ := all_n hi q
  refine ⟨⟨⟨u,s.weaken (include_task n q),e⟩,?_⟩,
    ⟨⟨v,Run.weaken t (include_task n q),g⟩,?_⟩⟩
  · rintro _ ⟨_,h,rfl⟩
    obtain ⟨w,p,z⟩ := h.trim (erase n q)
    exact b ⟨w,p,(z _ rfl).symm⟩
  rintro _ ⟨_,h,rfl⟩
  obtain ⟨w,p,z⟩ := Run.trim h (erase n q)
  exact c ⟨w,p,(z _ rfl).symm⟩

theorem infinite_records (hi : n≤6) {q : Aim} {u}
    (h : Stream 3 (coarse n q) (LinearMap.id : Op (W n) (W n)) u) :
    eventual u (strange n)≤adaptiveTable n q :=
  h.bound fun a r => (coarse_optimal hi q).2.2 ⟨a,r,rfl⟩

end

end Ternary
#print axioms Ternary.vacuum
#print axioms Ternary.coarse_optimal
#print axioms Ternary.infinite_records
