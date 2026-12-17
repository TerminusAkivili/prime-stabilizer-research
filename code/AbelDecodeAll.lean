import AbelCompress
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
variable {A : Op X Y} {B : Op Y Z} {u a : Label X} {v b : Label Y} {w : Label Z}

variable {T : Type} [AddCommGroup T] [Fintype T] {J : Type} [Fintype J]
    {p : ℕ} {ok : Op X T → Prop} {a : (X → ℂ) → ℝ}

variable {I : Type} [Fintype I] {s : Code X} {t : I → Code X} {F : J → Op X Y}
    {K : AddSubgroup (Label X)} {D : Finset J} {c : ℝ}

theorem Live.trim [Fact p.Prime] {Y : Type} [AddCommGroup Y] [Fintype Y]
    {A : Op X Y} (h : Live A) (y : Elementary p Y) (t : Elementary p T)
    (e : Fintype.card (checks A) * Fintype.card T=Fintype.card X) :
    ∃ B : Op X T,Live B ∧ checks B=checks A := by
  by_cases q : ∀ v ∈ locks A,v=0
  · have m := Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α:=checks A))
      ((h.clear q).trans e.symm)
    obtain ⟨E⟩ := Elementary.equiv y t m
    exact ⟨_,h.turn (Clifford.rename E)⟩
  push Not at q
  obtain ⟨v,hv,nv⟩ := q
  have d : (addOrderOf v).Prime := by
    rw [addOrderOf_eq_prime (y.labels v) nv];exact Fact.out
  obtain ⟨a⟩ := axis_exists d
  obtain ⟨x,g,b⟩ := h.decode hv a
  have l : Elementary p a.site := fun j => Subtype.ext ((y.move a.tr) j.val)
  obtain ⟨B,hB,r⟩ := g.trim l t (by rw [b];exact e)
  exact ⟨B,hB,r.trans b⟩
termination_by Fintype.card Y
decreasing_by exact a.smaller d


theorem decodable [Fact p.Prime] (x : Elementary p X) (t : Elementary p T)
    (i : K≤perp K) (e : Fintype.card K * Fintype.card T=Fintype.card X) :
    Decodable p T K := by
  obtain ⟨l⟩ := has_lift i
  let s : Code X := ⟨K,l⟩
  obtain ⟨A,g,b⟩ := s.leg.trim x t (by rw [s.leg_check];exact e)
  have h := g.transport x t
  rwa [b,s.leg_check] at h

theorem Decodable.signed (d : Decodable p T s.group) :
    ∃ A : Op X T,Live A ∧ s.supports A ∧ checks A=s.group := by
  obtain ⟨J,m,G,q,e⟩ := d
  obtain ⟨f,h⟩ := s.active
  have a : ∃ j,G j (s.proj f)≠0 := by
    by_contra! z
    exact (mass_pos h).ne' ((q.regular.balanced.total _).symm.trans
      (sum_eq_zero fun j _ => (mass_zero _).mpr (z j)))
  obtain ⟨j,n⟩ := a
  have p : G j≠0 := fun b => n (by rw [b];rfl)
  exact ⟨G j,⟨q.regular.safe j,p⟩,(s.select (e j p).ge).resolve_right
    (fun z => n (show (G j).comp s.proj f=0 by rw [z];rfl)),e j p⟩

end
end AbelPauli
#print axioms AbelPauli.decodable
#print axioms AbelPauli.Decodable.signed
