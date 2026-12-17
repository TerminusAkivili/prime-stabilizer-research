import HepRefine

namespace Heptad
open Finset RankTransfer ComplexConjugate AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open SevenBits (bit wt pm)
open SevenFlags (Labels phase)
open scoped Classical BigOperators
noncomputable section
variable {n i j a b c d r u v w : ℕ}
variable {x y : ℂ} {ψ : Inp} {f g : Reg → ℂ} {s t : Code Reg}
   {A : Op Reg Out} {l m : Labels}
variable {π τ : Perm}
variable {o z r' : Code Reg} {K H : AddSubgroup (Label Reg)} {Y : Type} [Fintype Y]
   {V : Y → Code Reg} {p : Label Reg}

abbrev Directions := AddSubgroup (Label Reg)

theorem cancel2 (p : Label Reg) : p+p=0 := by
  rw [← two_nsmul];exact (binary 7).labels _

structure Edge (H K : Directions) : Prop where
  lt : H<K
  pair : ∀ p∈K,p∉H → ∀ q∈K,q∉H → p+q∈H

def enlarge (H : Directions) (p : Label Reg) : Directions where
  carrier := {q | q∈H ∨ q+p∈H}
  zero_mem' := .inl H.zero_mem
  add_mem' := by
    intro x y hx hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact .inl (H.add_mem hx hy)
    · exact .inr (by rw [add_assoc];exact H.add_mem hx hy)
    · exact .inr (by rw [add_right_comm];exact H.add_mem hx hy)
    left
    have h := H.add_mem hx hy
    rw [add_add_add_comm,cancel2,add_zero] at h;exact h
  neg_mem' := by
    intro x hx;rw [neg_eq_of_add_eq_zero_left (cancel2 x)];exact hx

theorem Edge.exists_le (e : H<K) : ∃ L,Edge H L ∧ L≤K := by
  have p : ∃ v∈K,v∉H := by by_contra! m;exact e.not_ge (fun x => m x)
  obtain ⟨v,k,n⟩ := p
  refine ⟨enlarge H v,⟨⟨fun _ h => .inl h,
    fun h => n (h (show v∈enlarge H v from .inr (by rw [cancel2];exact H.zero_mem)))⟩,?_⟩,?_⟩
  · intro p hp ep q hq eq
    have d := H.add_mem (Or.resolve_left hp ep) (Or.resolve_left hq eq)
    rw [add_add_add_comm,cancel2,add_zero] at d
    exact d
  intro x hx
  rcases hx with a|a
  · exact e.le a
  have b := K.add_mem (e.le a) k
  rw [add_assoc,cancel2,add_zero] at b;exact b

theorem from_parent (h : Inside s t) (k : Signed t a) (e : lab a∈s.group) : Signed s a := by
  obtain ⟨b,w,q⟩ := word_of _ _ e
  rw [(h _ w).unique k q |>.symm]
  exact w

theorem Edge.agree (d : Edge s.group t.group) (h : Inside s t) (k : Inside s z)
    (j : z.group=t.group) (x : Signed t a) (y : Signed z a)
    (w : lab a∉s.group) : t=z := by
  refine same_code ?_ j
  intro b hb
  by_cases q : lab b∈s.group
  · exact k b (from_parent h hb q)
  have e := from_parent h (hb.product x) (by
    rw [lab_mul (hb.commutes x)];exact d.pair _ hb.mem q _ x.mem w)
  obtain ⟨c,hc,u⟩ := word_of z (lab b) (j.symm ▸ hb.mem)
  have f := (k _ e).unique (hc.product y) (by
    rw [lab_mul (hb.commutes x),lab_mul (hc.commutes y),u])
  have e₁ := signed_mul (hb.commutes x)
  have e₂ := signed_mul (hc.commutes y)
  rw [u,← f,← e₁] at e₂
  rw [← code_inj hc.1 hb.1 u (mul_right_cancel₀ (phase_ne a) e₂)]
  exact hc

end

end Heptad
#print axioms Heptad.Edge.exists_le
#print axioms Heptad.Edge.agree
