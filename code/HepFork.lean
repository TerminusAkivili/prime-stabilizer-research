import HepEdge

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

def two {α : Type} (a b : α) (x : Bool) := if x then a else b

structure Fork (s t z : Code Reg) : Prop where
  edge : Edge s.group t.group
  fst : Inside s t
  snd : Inside s z
  group : z.group=t.group
  ne : t≠z

theorem Edge.fork (e : Edge s.group t.group) (h : Inside s t) : ∃ z,Fork s t z := by
  obtain ⟨z,g,r,q⟩ := h.another e.lt
  exact ⟨z,e,h,r,g,q.symm⟩

theorem split_in (d : s.group<K) (k : K≤perp K) :
    ∃ t z,Fork s t z ∧ t.group≤K := by
  obtain ⟨H,e,h⟩ := Edge.exists_le d
  obtain ⟨l⟩ := has_lift (h.trans (k.trans (rev h)))
  obtain ⟨c,r⟩ := extend_code l e.lt.le
  obtain ⟨z,w⟩ := Edge.fork (t:=signCode l c) e r
  exact ⟨_,_,w,h⟩

theorem Fork.swap (p : Fork s t z) : Fork s z t :=
  ⟨by rw [p.group];exact p.edge,p.snd,p.fst,p.group.symm,p.ne.symm⟩

theorem Fork.outside (p : Fork s t z) (i : Signed t a) (h : lab a∉s.group) :
    Signed z (SevenFlags.neg a) := by
  have j : lab a∈z.group := p.group.symm ▸ i.mem
  rcases choose_sign i.1 j with k|k
  · exact (p.ne (p.edge.agree p.fst p.snd p.group i k h)).elim
  exact k

theorem Fork.all (p : Fork s t z) (e : o.group=t.group) (h : Inside s o) : t=o ∨ z=o := by
  have f : ∃ v∈t.group,v∉s.group := by by_contra! k;exact p.edge.lt.not_ge (fun x => k x)
  obtain ⟨v,k,n⟩ := f
  obtain ⟨b,u,rfl⟩ := word_of t _ k
  rcases choose_sign u.1 (show lab b∈o.group by rw [e];exact k) with q|q
  · exact .inl (p.edge.agree p.fst h e u q n)
  exact .inr (p.swap.edge.agree p.snd h (e.trans p.group.symm) (p.outside u n) q
    (by rw [(neg_spec u.1).2.1];exact n))

theorem Fork.gr (p : Fork s t z) : ∀ i,(two t z i).group=t.group := by
  intro i;cases i
  · exact p.group
  rfl

theorem Fork.inj (p : Fork s t z) : Function.Injective (two t z) := by
  intro i j;cases i <;> cases j <;> simp [two,p.ne,p.ne.symm]

theorem Fork.sub (p : Fork s t z) : ∀ i,Inside s (two t z i) := by
  intro i;cases i
  · exact p.snd
  exact p.fst

theorem Fork.sum (p : Fork s t z) : resolves s (two t z) := by
  apply resolve_parts t.sign.iso p.edge.lt.le p.gr p.inj p.sub
  intro c g h
  rcases p.all g h with q|q
  · exact ⟨true,q⟩
  exact ⟨false,q⟩

theorem Fork.run (p : Fork s t z) {a b : Score} {ok : Op Reg Out → Prop}
    (x : Run 2 ok t.proj a) (y : Run 2 ok z.proj b) : Run 2 ok s.proj (a+b) := by
  have r := execute_parts t.sign.iso p.gr p.inj p.sub (v:=two a b) (by
    intro i;cases i
    · exact y
    exact x)
  simpa only [Fintype.sum_bool,two,if_true,Bool.false_eq_true,if_false] using r

theorem Fork.divide (p : Fork s t z) {C : Code Reg → ℝ → Prop} {a b c : ℝ}
    (k : t.group≤K) (x : C t a) (y : C z b) (h : a+b≤c) : Divide C s c K := by
  refine ⟨Bool,inferInstance,two t z,two a b,p.sum,fun i => inside_iff.mp (p.sub i),?_,?_⟩
  · intro i;rw [p.gr]
    refine ⟨p.edge.lt,k,?_⟩
    cases i
    · exact y
    exact x
  rw [Fintype.sum_bool];exact h

end

end Heptad
#print axioms Heptad.split_in
#print axioms Heptad.Fork.outside
#print axioms Heptad.Fork.run
#print axioms Heptad.Fork.divide
