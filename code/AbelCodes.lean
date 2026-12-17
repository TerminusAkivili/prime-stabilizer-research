import AbelParallel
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

variable {H : AddSubgroup (Label X)}

theorem offset_onto (H : AddSubgroup (Label X)) : Function.Surjective (offset H) := by
  let S : Label X →+ Dual (Label X) :=
    ⟨⟨skew,by ext x : 1;exact skew_zero _⟩,by intro x y;ext z : 1;exact skew_hom _ _ _⟩
  have inj : Function.Injective S := (injective_iff_map_eq_zero S).mpr fun u => (perfect u).mp
  have bij : Function.Bijective S := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,by simp [Dual]⟩
  intro c
  obtain ⟨l,t⟩ := extend c
  obtain ⟨u,rfl⟩ := bij.surjective l
  exact ⟨u,DFunLike.ext _ _ t⟩

theorem Lift.nonzero (l : Lift H) (w : Dual H) : l.proj w ≠ 0 := by
  have hn : point (0:X)≠0 := (ray_point _).1
  obtain ⟨j,hj⟩ : ∃ j,l.proj j (point (0:X))≠0 := by
    by_contra! h
    apply hn
    rw [← l.recovers (point 0)];simp [h]
  obtain ⟨v,e⟩ := offset_onto H (w-j)
  intro z
  have y := l.moves w (point 0) v
  rw [z,LinearMap.zero_apply,e,sub_sub_cancel] at y
  have t := shift_mass v (l.proj j (point 0))
  rw [← y] at t
  exact hj ((mass_zero _).mp (t.symm.trans ((mass_zero _).mpr rfl)))

theorem Lift.self_link (l : Lift H) (w : Dual H) (h : u∈perp H) : links (l.proj w) u u :=
  link_iff.mpr ⟨1,one_ne_zero,fun f => by rw [one_smul,l.commutes w f h]⟩

theorem Lift.member_link (l : Lift H) (w : Dual H) (h : u ∈ H) : links (l.proj w) 0 u :=
  link_iff.mpr ⟨_,l.phase_ne w ⟨u,h⟩,fun f => by rw [shift_zero];exact l.eigen w f ⟨u,h⟩⟩

theorem Lift.check_link (l : Lift H) (w : Dual H) (h : u∈H) : links (l.proj w) u 0 :=
  link_iff.mpr ⟨_,inv_ne_zero (l.phase_ne w ⟨u,h⟩),fun f => by
    rw [shift_zero,proj_check l w ⟨u,h⟩,inv_smul_smul₀ (l.phase_ne _ _)]⟩

theorem Lift.link_test (l : Lift H) (w : Dual H) :
    links (l.proj w) u a ↔ u ∈ perp H ∧ a-u ∈ H := by
  constructor
  · intro p
    refine ⟨fun v g => by simpa using (l.check_link w g).skew p (l.nonzero w),?_⟩
    rw [← twice H]
    intro v g
    have z := (l.self_link w g).skew p (l.nonzero w)
    rw [sub_eq_add_neg,AddChar.map_add_eq_mul,← z,mul_comm,back]
  · rintro ⟨h,e⟩
    simpa using (l.member_link w e).add (l.self_link w h)

theorem Lift.iso (l : Lift H) : H ≤ perp H :=
  fun _ h => ((l.link_test 0).mp (l.check_link 0 h)).1

theorem Lift.checks (l : Lift H) (w : Dual H) : AbelPauli.checks (l.proj w)=H := by
  ext u
  rw [check_iff]
  exact ⟨fun h => by simpa using ((l.link_test _).mp h).2,l.check_link _⟩

theorem Lift.parallel (l : Lift H) : Parallel l.proj :=
  fun _ _ _ _ _ _ p => (l.link_test _).mpr ((l.link_test _).mp p)

end
end AbelPauli
#print axioms AbelPauli.Lift.parallel
#print axioms AbelPauli.Lift.checks
