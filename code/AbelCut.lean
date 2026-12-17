import AbelProduct
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

def point {I : Type} (i : I) (j : I) : ℂ := if j=i then 1 else 0

def cut {I J : Type} [Fintype I] (a : I → ℂ) (F : I × J → ℂ) (y : J) :=
  bracket a (column F y)

variable {F : X × Y → ℂ}

omit [Fintype Y] [AddCommGroup X] [AddCommGroup Y] in
theorem cut_point (x : X) (F : X × Y → ℂ) : cut (point x) F = row F x := by
  funext y
  simp [cut,bracket,point,column,row]

omit [AddCommGroup X] [AddCommGroup Y] in
theorem cut_at (f : X → ℂ) (F : X × Y → ℂ) (y : Y) :
    bracket (pair f (point y)) F = cut f F y := by
  unfold bracket
  rw [Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single y]
  · simp [pair,point,cut,bracket,column]
  · intro b _ h; simp [pair,point,h]
  · simp

/-- Projection on the left eigenspace realizes the partial inner product. -/
theorem cut_ray (hf : Ray f) (h : Ray F ∨ (Fintype.card X).Prime ∧ Terminal F)
    (hn : cut f F ≠ 0) : Ray (cut f F) := by
  let H := (modes f).map (left Y)
  let G := pair f (cut f F)
  have ng : G ≠ 0 := pair_ne hf.1 hn
  have sub : H ≤ modes G := by
    rintro v ⟨u,hu,rfl⟩
    exact pair_left _ _ hu
  obtain ⟨l,_⟩ := lift_of_vec ng sub
  obtain ⟨w,hw⟩ := l.partition G ng sub
  have axis (u : Label X) (hu : u ∈ modes f) (a : ℂ) (ha : shift u f=a • f) :
      l.phase w ⟨left Y u,AddSubgroup.mem_map.mpr ⟨u,hu,rfl⟩⟩ = a := by
    have e := l.eigen w G ⟨left Y u,AddSubgroup.mem_map.mpr ⟨u,hu,rfl⟩⟩
    rw [hw] at e
    exact scalar_unique ng (e.symm.trans (left_pair u a ha))
  have keep : cut f F = cut f (l.proj w F) := by
    funext y
    rw [← cut_at,← cut_at]
    apply l.overlap
    rintro ⟨v,⟨u,hu,rfl⟩⟩
    obtain ⟨a,_,ha⟩ := show u ∈ modes f from hu
    rw [axis u hu a ha]
    exact left_pair _ _ ha
  have ne : l.proj w F≠0 := by
    intro z
    rw [z] at keep
    exact hn (keep.trans (by funext y;simp [cut,bracket,column]))
  have ray : Ray (l.proj w F) := by
    rcases h with e|⟨p,t⟩
    · exact l.preserve w F e ne
    have eq : Fintype.card H=Fintype.card X := by
      rw [← Nat.card_eq_fintype_card, AddSubgroup.card_map_of_injective (left_inj X Y),
        Nat.card_eq_fintype_card,hf.size]
    exact t H (eq.symm ▸ p) l w ne
  have col (y : Y) : ∃ a : ℂ, column (l.proj w F) y = a • f := by
    apply one_line hf.self_dual hf.1 le_rfl
    intro u hu a ha
    have e := l.eigen w F ⟨left Y u,AddSubgroup.mem_map.mpr ⟨u,hu,rfl⟩⟩
    rw [axis u hu a ha] at e
    exact left_eigen.mp e y
  choose a ha using col
  have eq : l.proj w F=pair f a := by
    funext ⟨x,y⟩
    exact (congrFun (ha y) x).trans (mul_comm _ _)
  rw [eq] at ray
  have t : cut f F = (mass f:ℂ) • a := by
    rw [keep]
    funext y
    change bracket f _ = _
    rw [ha,bracket_scale,bracket_self,mul_comm]
    rfl
  rw [t]
  exact ray.parts.2.scale (Complex.ofReal_ne_zero.mpr (mt (mass_zero f).mp hf.1))

theorem Ray.cut (h : Ray F) (hf : Ray f) (hn : cut f F ≠ 0) :
    Ray (cut f F) := cut_ray hf (.inl h) hn

theorem Terminal.cut (h : Terminal F) (hp : (Fintype.card X).Prime) (hf : Ray f)
    (hn : cut f F ≠ 0) : Ray (cut f F) := cut_ray hf (.inr ⟨hp,h⟩) hn

end
end AbelPauli
#print axioms AbelPauli.cut_ray
