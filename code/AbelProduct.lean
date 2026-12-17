import AbelSplit
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

variable {h : Y → ℂ}
omit [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y] in
theorem pair_ne (a : f≠0) (b : h≠0) : pair f h ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp a
  obtain ⟨y,hy⟩ := Function.ne_iff.mp b
  exact fun e => mul_ne_zero (show f x≠0 from hx) (show h y≠0 from hy) (congrFun e (x,y))

omit [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y] in
theorem pair_parts (e : pair f h≠0) : f≠0 ∧ h≠0 := by
  constructor
  · intro k; exact e (by rw [k];funext t;simp [pair])
  · intro k; exact e (by rw [k];funext t;simp [pair])

omit [Fintype X] [Fintype Y] in
theorem left_pair (u : Label X) (a : ℂ) (t : shift u f=a • f) :
    shift (left Y u) (pair f h)=a • pair f h := by
  simpa [merge,pair,t,funext_iff,mul_assoc] using shift_pair u 0 f h

omit [Fintype X] [Fintype Y] in
theorem right_pair (v : Label Y) (a : ℂ) (t : shift v h=a • h) :
    shift (right X v) (pair f h)=a • pair f h := by
  simpa [merge,pair,t,funext_iff,mul_left_comm] using shift_pair 0 v f h

theorem pair_left (f : X → ℂ) (h : Y → ℂ) : modes f ≤ lhs (pair f h) := by
  rintro u ⟨a,ha,t⟩
  exact ⟨a,ha,left_pair _ _ t⟩

theorem pair_right (f : X → ℂ) (h : Y → ℂ) : modes h ≤ rhs (pair f h) := by
  rintro v ⟨a,ha,t⟩
  exact ⟨a,ha,right_pair _ _ t⟩

theorem Ray.tensor (a : Ray f) (b : Ray h) : Ray (pair f h) := by
  refine ⟨pair_ne a.1 b.1,?_⟩
  intro w hw
  obtain ⟨u,v,rfl⟩ := unmerge w
  have m : u ∈ modes f := by
    apply a.2
    intro y hy
    rw [← skew_left y u v]
    exact hw _ (pair_left f h hy)
  have n : v ∈ modes h := by
    apply b.2
    intro y hy
    rw [← skew_right y v u]
    exact hw _ (pair_right f h hy)
  exact (modes _).add_mem (pair_left f h m) (pair_right f h n)

theorem split_pair (hn : pair f h≠0) : Split (pair f h) := by
  apply split_of_one
  intro u v he
  obtain ⟨c,hc,t⟩ := he
  rw [shift_pair] at t
  obtain ⟨x,hx⟩ := Function.ne_iff.mp (pair_parts hn).1
  obtain ⟨y,hy⟩ := Function.ne_iff.mp (pair_parts hn).2
  change f x ≠ 0 at hx
  change h y ≠ 0 at hy
  have eq (z : X) : shift u f z * shift v h y = c*(f z*h y) := congrFun t (z,y)
  have ne : shift v h y ≠ 0 := by
    intro e
    have k := eq x
    rw [e,mul_zero] at k
    exact mul_ne_zero hc (mul_ne_zero hx hy) k.symm
  apply pair_left
  refine ⟨c*h y / shift v h y,div_ne_zero (mul_ne_zero hc hy) ne,?_⟩
  funext z
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff ne,eq]
  ring

theorem Ray.parts (e : Ray (pair f h)) : Ray f ∧ Ray h := by
  have s := split_pair e.1
  obtain ⟨hf,hh⟩ := pair_parts e.1
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hh
  have k : Ray (f x • h) := by
    have r : row (pair f h) x=f x • h := rfl
    have ne := smul_ne_zero (show f x≠0 from hx) hh
    rw [← r] at ne ⊢
    exact ray_of_lagrangian ne (s.rhs e) (rhs_le _ _)
  have q : Ray (h y • f) := by
    have r : column (pair f h) y=h y • f := funext (fun _ => mul_comm _ _)
    have ne := smul_ne_zero (show h y≠0 from hy) hf
    rw [← r] at ne ⊢
    exact ray_of_lagrangian ne (s.lhs e) (lhs_le _ _)
  constructor
  · simpa only [inv_smul_smul₀ (show h y≠0 from hy)] using q.scale (inv_ne_zero (show h y≠0 from hy))
  · simpa only [inv_smul_smul₀ (show f x≠0 from hx)] using k.scale (inv_ne_zero (show f x≠0 from hx))

theorem Ray.has_label (hf : Ray f) (size : 1 < Fintype.card X) :
    ∃ v ∈ modes f, v≠0 := by
  letI : Nontrivial (modes f) := Fintype.one_lt_card_iff_nontrivial.mp (hf.size ▸ size)
  obtain ⟨v,hv⟩ := exists_ne (0:modes f)
  exact ⟨v,v.property,fun e => hv (Subtype.ext e)⟩

theorem Critical.no_left (e : Critical (pair f h)) (hf : Ray f) (size : 1 < Fintype.card X) :
    False := by
  obtain ⟨u,hu,ne⟩ := hf.has_label size
  exact ne (left_inj X Y ((e.free _ (pair_left f h hu)).trans (map_zero _).symm))

theorem Critical.no_right (e : Critical (pair f h)) (hh : Ray h) (size : 1 < Fintype.card Y) :
    False := by
  obtain ⟨v,hv,ne⟩ := hh.has_label size
  exact ne (right_inj X Y ((e.free _ (pair_right f h hv)).trans (map_zero _).symm))

end
end AbelPauli
#print axioms AbelPauli.Ray.tensor
#print axioms AbelPauli.Ray.parts
