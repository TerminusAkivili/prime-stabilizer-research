import TernaryPay

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

/-- A reward on signed physical subspaces. Its symmetries must be
proved before any representative calculation is usable. -/
structure Objective (n : ℕ) where
  last : {r : ℕ} → (Fin r → V n) → W r → ℕ
  rel : ∀ {r} {k h : Fin r → V n} {s t : W r} {P : Action n},
    Good k → Good h → Rel P k h s t → last k s=last h t

def menu (k : Fin r → V n) := Finset.univ.filter (Ahead k)
@[simp] theorem in_menu {k : Fin r → V n} {v : V n} : v ∈ menu k ↔ Ahead k v := by simp [menu]

namespace Objective
variable (D : Objective n)

/-- One direction is selected after the preceding answers. -/
def adaptive : ℕ → {r : ℕ} → (Fin r → V n) → W r → ℕ
  | 0,_,k,s => D.last k s
  | d+1,_,k,s => (menu k).sup (fun v => ∑ c : F,adaptive d (sn k v) (sn s c))

/-- A common flag is selected for all syndromes. -/
def fixed : ℕ → {r : ℕ} → (Fin r → V n) → ℕ
  | 0,_,k => ∑ s,D.last k s
  | d+1,_,k => (menu k).sup (fun v => fixed d (sn k v))

def branch (d : ℕ) (k : Fin r → V n) (s : W r) (v : V n) :=
  ∑ c : F,D.adaptive d (sn k v) (sn s c)

variable {k h : Fin r → V n} {s t : W r} {P : Action n}

theorem bound_a {v : V n} (a : Ahead k v) (d : ℕ) (s : W r) :
    D.branch d k s v ≤ D.adaptive (d+1) k s := by
  rw [adaptive]
  exact le_sup (f:=fun v => D.branch d k s v) (in_menu.mpr a)

theorem bound_f {v : V n} (a : Ahead k v) (d : ℕ) :
    D.fixed d (sn k v) ≤ D.fixed (d+1) k := by
  rw [fixed]
  exact le_sup (f:=fun v => D.fixed d (sn k v)) (in_menu.mpr a)

theorem adv_rel (d : ℕ) (g : Good k) (j : Good h) (a : Rel P k h s t) :
    D.adaptive d k s=D.adaptive d h t := by
  induction d generalizing r P k h s t with
  | zero => exact D.rel g j a
  | succ d ih =>
    have one {r : ℕ} {P : Action n} {k h : Fin r → V n} {s t : W r}
        (g : Good k) (j : Good h) (a : Rel P k h s t) :
        D.adaptive (d+1) k s≤D.adaptive (d+1) h t := by
      rw [adaptive]
      apply Finset.sup_le
      intro v hv
      have b := in_menu.mp hv
      have p := a.ahead g b
      refine le_trans (le_of_eq ?_) (D.bound_a p d t)
      apply sum_congr rfl
      intro c _
      have u := a.push (v:=v) (w:=P.op v) (z:=0) (by simp) c
      rw [show dot 0 t=0 by simp [dot],zero_add] at u
      exact ih (g.next b) (j.next p) u
    exact le_antisymm (one g j a) (one j g (a.symm g))

theorem fixed_rel (d : ℕ) (g : Good k) (j : Good h) (a : Rel P k h s t) :
    D.fixed d k=D.fixed d h := by
  induction d generalizing r P k h s t with
  | zero =>
    choose b p _ using a
    let x := List.ofFn (fun i => code (b i))
    have q (i : Fin r) : dig r (atN x i)=b i := by
      simp [x,atN]
    have e : Function.Bijective (times (r:=r) x) :=
      times_bij (P:=P) (k:=k) (h:=h) (fun i => by rw [q,p]) g
    rw [fixed,fixed,← (Equiv.ofBijective _ e).sum_comp (D.last k)]
    exact sum_congr rfl fun w _ => D.rel (P:=P) g j
      (fun i => ⟨dig r (atN x i),by rw [q,p],rfl⟩)
  | succ d ih =>
    have one {r : ℕ} {P : Action n} {k h : Fin r → V n} {s t : W r}
        (g : Good k) (j : Good h) (a : Rel P k h s t) :
        D.fixed (d+1) k≤D.fixed (d+1) h := by
      rw [fixed]
      apply Finset.sup_le
      intro v hv
      have b := in_menu.mp hv
      have p := a.ahead g b
      exact le_trans (le_of_eq (ih (g.next b) (j.next p)
        (a.push (v:=v) (w:=P.op v) (z:=0) (by simp) 0))) (D.bound_f p d)
    exact le_antisymm (one g j a) (one j g (a.symm g))

theorem branches (d : ℕ) (g : Good k) (j : Good h) (a : Rel P k h s t)
    {v w : V n} {z : W r} (b : Ahead k v) (p : Ahead h w) (e : P.op v=lin h z+w) :
    D.branch d k s v=D.branch d h t w ∧ D.fixed d (sn k v)=D.fixed d (sn h w) := by
  refine ⟨?_,D.fixed_rel d (g.next b) (j.next p) (a.push e 0)⟩
  rw [branch,branch,← Equiv.sum_comp (Equiv.addLeft (dot z t)) (fun c => D.adaptive d (sn k v) (sn s c))]
  exact sum_congr rfl fun c _ => D.adv_rel d (g.next b) (j.next p) (a.push e c)

end Objective

end

end Ternary
#print axioms Ternary.Objective.fixed_rel
#print axioms Ternary.Objective.adv_rel
