import SynthField
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}

open RankTransfer
variable {X : Type} [Fintype X] {f : X → ℂ} {i : X}

def Form (L : Subfield ℂ) (f : X → ℂ) (n : ℕ) (z : ℂ) :=
  ∃ a : (Fin n → X) → ℂ,(∀ u,a u∈L) ∧ ∑ u,a u*copies n f u=z

theorem Form.monomial (a : Fin n → X) (e : z∈L) :
    Form L f n (z*copies n f a) := by
  refine ⟨fun x => if x=a then z else 0,fun x => ?_,?_⟩
  · by_cases h : x=a <;> simp [e,h]
  simp [ite_mul]

theorem Form.const (e : f i=1) (v : z∈L) (n : ℕ) : Form L f n z := by
  simpa [copies,e] using (Form.monomial (f:=f) (fun _ : Fin n => i) v)

theorem Form.add (u : Form L f n z) (v : Form L f n w) : Form L f n (z+w) := by
  obtain ⟨a,r,b⟩ := u;obtain ⟨c,t,d⟩ := v
  exact ⟨fun x => a x+c x,fun x => L.add_mem (r x) (t x),by
    simp only [add_mul,sum_add_distrib,b,d]⟩

theorem Form.mul (u : Form L f n z) (v : Form L f k w) : Form L f (n+k) (z*w) := by
  obtain ⟨a,r,b⟩ := u;obtain ⟨c,t,d⟩ := v
  let l (x : Fin (n+k) → X) := fun j : Fin n => x (Fin.castAdd k j)
  let m (x : Fin (n+k) → X) := fun j : Fin k => x (Fin.natAdd n j)
  refine ⟨fun x => a (l x)*c (m x),fun _ => L.mul_mem (r _) (t _),?_⟩
  rw [← b,← d,← Equiv.sum_comp (Fin.appendEquiv n k),Fintype.sum_prod_type,sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [l,m,copies,Fin.prod_univ_add,Fin.appendEquiv_apply,Fin.append_left,Fin.append_right]
  exact mul_mul_mul_comm _ _ _ _

theorem Form.pad (e : f i=1) (u : Form L f n z) (h : n≤k) : Form L f k z := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  simpa only [mul_one] using u.mul (Form.const e L.one_mem m)

theorem polynomial_form (e : f i=1) (h : z∈Algebra.adjoin L (Set.range f)) :
    ∃ n, Form L f n z := by
  induction h using Algebra.adjoin_induction with
  | mem x k =>
    obtain ⟨t,rfl⟩ := k
    exact ⟨1,by simpa [copies] using (Form.monomial (f:=f) (fun _ : Fin 1 => t) L.one_mem)⟩
  | algebraMap r => exact ⟨0,Form.const e r.property 0⟩
  | add _ _ _ _ u v =>
    obtain ⟨n,a⟩ := u;obtain ⟨m,b⟩ := v
    exact ⟨max n m,(a.pad e (le_max_left _ _)).add (b.pad e (le_max_right _ _))⟩
  | mul _ _ _ _ u v =>
    obtain ⟨n,a⟩ := u;obtain ⟨m,b⟩ := v
    exact ⟨_,a.mul b⟩

end
end Synthesis
#print axioms Synthesis.polynomial_form
