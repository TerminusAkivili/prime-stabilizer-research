import AbelDecoder
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

scoped instance primeFact (p : Nat.Primes) : Fact (p.val.Prime) := ⟨p.property⟩

/-- A postselected record. Each intermediate factor is an actual prime-order
projective outcome in a fixed logical coordinate system. -/
inductive Route : {X : Type} → [AddCommGroup X] → [Fintype X] → (p : Nat.Primes) →
    ((X → ℂ) →ₗ[ℂ] (ZMod p.val → ℂ)) → Prop
  | finish {X : Type} [AddCommGroup X] [Fintype X] (p : Nat.Primes)
      (e : X ≃+ ZMod p.val) : Route p (Clifford.rename e).map.toLinearMap
  | next {X : Type} [AddCommGroup X] [Fintype X] {u : Label X}
      (hp : (addOrderOf u).Prime) (a : Axis u) (x : a.Y) {p : Nat.Primes}
      {B : (a.site → ℂ) →ₗ[ℂ] (ZMod p.val → ℂ)}
      (s : Route p B) : Route p (B.comp (a.decode x))

variable {p : Nat.Primes} {A : (X → ℂ) →ₗ[ℂ] (ZMod p.val → ℂ)}

theorem Route.safe (h : Route p A) : Safe A := by
  induction h with
  | finish p e => exact (Clifford.rename e).safe
  | next hp a x s ih => exact ih.comp (a.decode_safe x)

theorem Route.divisor (h : Route p A) : p.val ∣ Fintype.card X := by
  induction h with
  | finish p e => rw [Fintype.card_congr e.toEquiv,ZMod.card]
  | next hp a x s ih => rw [← a.size hp]; exact dvd_mul_of_dvd_right ih _

theorem Route.power (h : Route p A) (d : ℕ) (e : ∀ x : X, d • x=0) : p.val ∣ d := by
  induction h with
  | finish p t =>
    have k := congrArg t (e (t.symm 1))
    rw [map_nsmul,t.apply_symm_apply,nsmul_eq_mul,mul_one,map_zero] at k
    exact (ZMod.natCast_eq_zero_iff d _).mp k
  | next hp a x s ih =>
    apply ih
    intro y
    obtain ⟨z,hz⟩ := a.tr.lab.surjective (y.val,0)
    have t := congrArg a.tr.lab (show d • z=0 from
      Prod.ext (e z.1) (char_power e z.2))
    rw [map_nsmul,hz,map_zero] at t
    exact Subtype.ext (congrArg Prod.fst t)

structure Menu (X : Type) [AddCommGroup X] [Fintype X] where
  I : Type
  [fin : Fintype I]
  prime : I → Nat.Primes
  branch : (i : I) → (X → ℂ) →ₗ[ℂ] (ZMod (prime i).val → ℂ)
  path : ∀ i, Route (prime i) (branch i)
  covers : ∀ f : X → ℂ, f≠0 → ¬Ray f → ∃ i, branch i f≠0 ∧ ¬Ray (branch i f)

attribute [instance] Menu.fin

set_option maxHeartbeats 1200000 in
theorem one_copy (X : Type) [AddCommGroup X] [Fintype X] : Nonempty (Menu X) := by
  suffices ∀ n, ∀ (Y : Type) [AddCommGroup Y] [Fintype Y],
      Fintype.card Y=n → Nonempty (Menu Y) from this _ X rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Y _ _ hy
    by_cases prime : (Fintype.card Y).Prime
    · let p : Nat.Primes := ⟨_,prime⟩
      letI : Fact p.val.Prime := ⟨prime⟩
      obtain ⟨e⟩ := coord_of_prime (p:=p.val) (X:=Y) rfl
      let T := Clifford.rename e
      refine ⟨⟨Unit,fun _ => p,fun _ => T.map.toLinearMap,fun _ => Route.finish p e,?_⟩⟩
      intro f hf h
      exact ⟨(),T.ne hf,mt T.ray_iff.mp h⟩
    let U := {u : Label Y // (addOrderOf u).Prime}
    let a (u : U) := Classical.choice (axis_exists u.property)
    let m (u : U) := Classical.choice (ih _ (lt_of_lt_of_eq ((a u).smaller u.property) hy)
      (a u).site rfl)
    let J := Σ u : U, (a u).Y × (m u).I
    refine ⟨⟨J,fun j => (m j.1).prime j.2.2,fun j =>
      ((m j.1).branch j.2.2).comp ((a j.1).decode j.2.1),
      fun j => .next j.1.property _ _ ((m j.1).path j.2.2),?_⟩⟩
    intro f hf no
    obtain ⟨u,hp,g,e,k⟩ := nonray_step hf no prime
    let v : U := ⟨u,hp⟩
    obtain ⟨x,hx,r⟩ := (a v).accepts e k
    obtain ⟨i,hi,t⟩ := (m v).covers _ hx r
    exact ⟨⟨v,x,i⟩,hi,t⟩

end
end AbelPauli
#print axioms AbelPauli.one_copy
#print axioms AbelPauli.Route.safe
#print axioms AbelPauli.Route.power
