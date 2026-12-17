import AbelBraid
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

variable {p : ℕ} [Fact p.Prime]
abbrev tors (p : ℕ) (X : Type) [AddCommGroup X] := killed p (Label X)
variable {H : AddSubgroup (Label X)}
variable {a b : Dual H} {u : Label X}
def Edge (p : ℕ) (x y : X → ℂ) (U : Module.End ℂ (X → ℂ)) (c : ℂ) :=
  c≠0 ∧ U x=c • y ∧ (U^p) x=c^p • x

omit [Fact p.Prime] in
theorem Lift.step (l : Lift H) (t : Torsion p H) (a : Dual H) (u : Label X) :
    l.proj a (((op u)^p) f) = ((op u)^p) (l.proj a f) := by
  have h : p • u ∈ perp H := by
    intro v hv
    rw [← skew_transfer,t v hv,skew_zero]
  rw [op_power,LinearMap.smul_apply,LinearMap.smul_apply,map_smul]
  exact congrArg _ (l.commutes a f h)

omit [Fact p.Prime] in
theorem Lift.edge_from (l : Lift H) (t : Torsion p H)
    (hv : u ∈ modes f) (e : b-offset H u=a) :
    ∃ c : ℂ, Edge p (l.proj a f) (l.proj b f) (op u) c := by
  obtain ⟨c,hc,h⟩ := hv
  refine ⟨c,hc,?_,?_⟩
  · rw [← e,show (op u) _ = shift u (l.proj (b-offset H u) f) from rfl,
      ← l.moves,h,map_smul]
  · rw [← l.step t,pow_on (U:=op u) h,map_smul]

theorem Lift.edge (l : Lift H) (hf : Critical f) (iso : H ≤ perp H) (t : Torsion p H)
    (sz : p < Fintype.card H) (ha : l.proj a f ≠ 0) (hb : l.proj b f ≠ 0)
    {r n : ℕ} (hn : n%p=1) (all : ∀ v : Label X, p^r • (n • v) = 0) :
    ∃ (u : Label X) (c : ℂ), p^r • u=0 ∧ offset H u=b-a ∧
      Edge p (l.proj a f) (l.proj b f) (op u) c := by
  obtain ⟨v,hv,e⟩ := direction t.coe sz a b
  let g := l.line b v f
  have ea : l.proj a g = l.proj a f := by simp [g,l.line_proj _ _ iso,e]
  have eb : l.proj b g = l.proj b f := by simp [g,l.line_proj _ _ iso]
  have pr : (Fintype.card (AddSubgroup.zmultiples v.val)).Prime := by
    rw [axis_size (show v.val ≠ 0 from fun k => hv (Subtype.ext k)) (t _ v.property)]
    exact Fact.out
  have hg : g≠0 := fun k => hb (by rw [← eb,k,map_zero])
  have h : Ray g := hf.test _ pr _ _ hg
  obtain ⟨u,hu,k⟩ := l.shift_edge g h (ea ▸ ha) (eb ▸ hb)
  have eq : offset H (n • u) = b-a := by
    rw [map_nsmul,one_mod hn (t.dual _),← k,sub_sub_cancel]
  obtain ⟨c,hc⟩ := l.edge_from (a:=a) (b:=b) t ((modes g).nsmul_mem hu n)
    (by rw [eq,sub_sub_cancel])
  rw [ea,eb] at hc
  exact ⟨_,c,all u,eq,hc⟩


omit [Fact p.Prime] [Fintype X] [AddCommGroup X] in
theorem Edge.twice {x y : X → ℂ} {α : ℂ} {U : Module.End ℂ (X → ℂ)} (e : Edge p x y U α) :
    (U^(2*p)) x=α^(2*p) • x := by
  rw [two_mul,pow_add,pow_add,Module.End.mul_apply,e.2.2,map_smul,e.2.2,smul_smul]

omit [Fact p.Prime] in
theorem Edge.power {x y : X → ℂ} {α : ℂ} (e : Edge p x y (op u) α) (hx : x≠0) :
    p • u ∈ modes x := by
  have t := e.2.2
  rw [op_power,LinearMap.smul_apply] at t
  exact eigen_mem hx (a:=(u.2 u.1 ^ p.choose 2)⁻¹ * α^p) (by
      rw [mul_smul,← t,inv_smul_smul₀ (pow_ne_zero _ (dne _ _))]; rfl)

end
end AbelPauli
#print axioms AbelPauli.Lift.edge
