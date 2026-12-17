import AbelMetric
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

theorem separate (M : AddSubgroup X) {x : X} (h : x ∉ M) :
    ∃ c : Dual X, c x ≠ 1 ∧ ∀ u ∈ M, c u = 1 := by
  have hn : (QuotientAddGroup.mk' M) x ≠ 0 :=
    mt (QuotientAddGroup.eq_zero_iff x).mp h
  obtain ⟨c,hc⟩ := AddChar.exists_apply_ne_zero.mpr hn
  refine ⟨c.compAddMonoidHom (QuotientAddGroup.mk' M),hc,?_⟩
  intro u hu
  change c (↑u : X ⧸ M) = 1
  rw [(QuotientAddGroup.eq_zero_iff _).mpr hu,AddChar.map_zero_eq_one]

theorem annihilate (M : AddSubgroup (Dual X)) (h : ∃ a, a ∉ M) :
    ∃ x : X, x≠0 ∧ ∀ c ∈ M, (c:Dual X) x=1 := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨k,t,e⟩ := separate _ ha
  obtain ⟨x,rfl⟩ := AddChar.doubleDualEquiv.surjective k
  refine ⟨x,?_,e⟩
  rintro rfl
  exact t (AddChar.map_zero_eq_one a)

omit [Fintype X] in
theorem two_chars {a b : Dual X} {x : X} (h : a x = b x) (y : X)
    (hy : y ∈ AddSubgroup.zmultiples x) : a y = b y := by
  let A : AddSubgroup X := {
    carrier := {z | a z=b z}
    zero_mem' := by simp
    add_mem' := fun {z w} hz hw => by
      change a z = b z at hz
      change a w = b w at hw
      simp [AddChar.map_add_eq_mul,hz,hw]
    neg_mem' := fun {z} hz => by
      change a z = b z at hz
      change a (-z) = b (-z)
      have ha := back a z
      rw [hz] at ha
      have e := ha.trans (back b z).symm
      have ne : b z ≠ 0 := by intro t; simp [t] at ha
      exact mul_right_cancel₀ ne e }
  exact (AddSubgroup.zmultiples_le.mpr (show x ∈ A from h)) hy

variable {H K : AddSubgroup (Label X)}
namespace Lift
variable (l : Lift H) (w : Dual H) (f : X → ℂ)

def restrict (e : K ≤ H) : Lift K where
  c u := l.c (AddSubgroup.inclusion e u)
  unit _ := l.unit _
  zero := l.zero
  product u v := l.product (AddSubgroup.inclusion e u) (AddSubgroup.inclusion e v)

def sectionOf (e : K ≤ H) (a : Dual H) :=
  (l.restrict e).proj (a.compAddMonoidHom (AddSubgroup.inclusion e))

theorem proj_other {z : Dual H} (hn : w≠z) : l.proj w (l.proj z f) = 0 := by
  apply (mass_zero _).mp
  apply Complex.ofReal_injective
  rw [← l.spectral_weight,Complex.ofReal_zero]
  exact l.disjoint _ _ hn.symm

theorem subcommute (iso : H ≤ perp H) (e : K ≤ H) (a : Dual H) :
    l.proj w (l.sectionOf e a f) = l.sectionOf e a (l.proj w f) := by
  rw [sectionOf,(l.restrict e).on_vec,map_smul,map_sum,(l.restrict e).on_vec]
  congr 1
  exact sum_congr rfl (fun u _ => by rw [map_smul,l.commutes _ _ (iso (e u.property))])

theorem section_proj (iso : H ≤ perp H) (e : K ≤ H) (a : Dual H) :
    l.proj w (l.sectionOf e a f) =
      if ∀ u : K, w (AddSubgroup.inclusion e u) = a (AddSubgroup.inclusion e u)
      then l.proj w f else 0 := by
  rw [l.subcommute _ _ iso]
  have he : l.sectionOf e w (l.proj w f)=l.proj w f :=
    (l.restrict e).fixes _ _ (fun u => l.eigen w f (AddSubgroup.inclusion e u))
  split
  · next ht =>
      have t : a.compAddMonoidHom (AddSubgroup.inclusion e) =
          w.compAddMonoidHom (AddSubgroup.inclusion e) :=
        DFunLike.ext _ _ (fun u => (ht u).symm)
      rw [sectionOf,t]
      exact he
  · next ht =>
      have t : a.compAddMonoidHom (AddSubgroup.inclusion e) ≠
          w.compAddMonoidHom (AddSubgroup.inclusion e) :=
        fun h => ht (fun u => (DFunLike.congr_fun h u).symm)
      conv_lhs => rhs; rw [← he]
      exact (l.restrict e).proj_other _ _ t

def line (u : H) := l.sectionOf (AddSubgroup.zmultiples_le.mpr u.property) w

theorem line_proj (iso : H ≤ perp H) (a : Dual H) (u : H) :
    l.proj w (l.line a u f) = if w u=a u then l.proj w f else 0 := by
  rw [line,l.section_proj _ _ iso]
  congr 1
  apply propext
  constructor
  · intro h
    exact h ⟨u.val,AddSubgroup.mem_zmultiples u.val⟩
  intro h v
  exact two_chars h _ (by
    obtain ⟨n,t⟩ := AddSubgroup.mem_zmultiples_iff.mp v.property
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n,Subtype.ext t⟩)

theorem resolve {g : X → ℂ} (h : ∀ z, l.proj z f = l.proj z g) : f=g := by
  rw [← l.recovers f, ← l.recovers g]
  exact sum_congr rfl (fun i _ => h i)

theorem branch (hn : f ≠ 0) : ∃ z, l.proj z f ≠ 0 := by
  by_contra! h
  exact hn (by rw [← l.recovers f]; simp [h])

theorem fixed_of_const {u : H}
    (e : ∀ z : Dual H, l.proj z f ≠ 0 → z u=w u) : u.val ∈ modes f := by
  refine ⟨_,l.phase_ne w u,?_⟩
  conv_lhs => rhs; rw [← l.recovers f]
  conv_rhs => rhs; rw [← l.recovers f]
  rw [shift_sum,Finset.smul_sum]
  refine sum_congr rfl (fun z _ => ?_)
  rw [l.eigen]
  by_cases h : l.proj z f=0
  · simp [h]
  simp [phase,e z h]

end Lift
end
end AbelPauli
#print axioms AbelPauli.separate
#print axioms AbelPauli.Lift.line_proj
#print axioms AbelPauli.Lift.fixed_of_const
