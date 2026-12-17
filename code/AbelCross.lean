import AbelThree
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

omit [AddCommGroup X] in
theorem br_add (f g h : X → ℂ) :
    bracket f (g+h)=bracket f g+bracket f h := by simp [bracket,mul_add,sum_add_distrib]

omit [AddCommGroup X] in
theorem br_left_add (f g h : X → ℂ) :
    bracket (f+g) h=bracket f h+bracket g h := by simp [bracket,add_mul,sum_add_distrib]

variable {u : Label X} {a b : ℂ}

theorem eig_distinct (hn : f≠0) (e : shift u f=a • f)
    (t : shift u g=b • g) (h : a≠b) : bracket f g=0 := by
  have k := shift_bracket u f g
  rw [e,t,bracket_scale_left,bracket_scale] at k
  have m : conj a*a=1 := by
    rw [Complex.conj_mul',← Complex.ofReal_pow,eigen_unit hn e,Complex.ofReal_one]
  by_contra ne
  apply h
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one m)
  rw [m]
  exact (mul_right_cancel₀ ne (by rw [mul_assoc,k,one_mul] :
    conj a*b*bracket f g=1*bracket f g)).symm

theorem cross_coeff (hn : f≠0) (e : shift u f=a • f) (ng : u ∉ modes g)
    (z : coeff g u=0) (r : f+g≠0 → Ray (f+g)) :
    coeff (f+g) u=0 ∨ coeff (f+g) u= -coeff f u := by
  have t : f+g ≠ 0 := by
    intro t
    have h : g= -f := by exact eq_neg_of_add_eq_zero_right t
    apply ng
    refine ⟨a,?_,?_⟩
    · intro z; have m:=eigen_unit hn e; simp [z] at m
    rw [h,← neg_one_smul ℂ,shift_scale,e,smul_comm]
  by_cases m : u ∈ modes (f+g)
  · right
    obtain ⟨c,hc,i⟩ := m
    have h : a≠c := by
      rintro rfl
      apply ng
      rw [shift_add,e,smul_add] at i
      exact ⟨_,hc,add_left_cancel i⟩
    have d := eig_distinct hn e i h
    have d' : bracket (f+g) f=0 := by rw [← bracket_symm,d,map_zero]
    have s : bracket f (shift u (f+g))=0 := by rw [i,bracket_scale,d,mul_zero]
    rw [shift_add,br_add] at s
    unfold coeff at *
    rw [shift_add,br_add,br_left_add _ _ (shift u g),z,add_zero,e,bracket_scale,d',mul_zero,zero_add]
    rw [e] at s
    exact (eq_neg_of_add_eq_zero_right s)
  exact .inl ((r t).off m)

theorem cross_mode (hn : f≠0) (e : shift u f=a • f) (hg : Ray g)
    (plus : f+g≠0 → Ray (f+g)) (minus : f-g≠0 → Ray (f-g)) : u ∈ modes g := by
  by_contra no
  have t := hg.off no
  have t' : u ∉ modes (-g) := by
    rintro ⟨c,hc,i⟩
    rw [← neg_one_smul ℂ,cancel_shift (neg_ne_zero.mpr one_ne_zero)] at i
    exact no ⟨c,hc,i⟩
  have s := (hg.scale (neg_ne_zero.mpr one_ne_zero : (-1:ℂ)≠0))
  rw [neg_one_smul] at s
  rw [sub_eq_add_neg] at minus
  have k : coeff (f+g) u+coeff (f+ -g) u = 2*coeff f u := by
    unfold coeff at *
    rw [← neg_one_smul ℂ g,shift_add,shift_add,shift_scale,br_left_add,br_left_add,
      bracket_scale_left,br_add,br_add,br_add,br_add,bracket_scale,bracket_scale,t]
    simp only [map_neg,map_one]
    ring
  have ne : coeff f u≠0 := by
    rw [coeff,e,bracket_scale,bracket_self]
    apply mul_ne_zero
    · intro z; have m:=eigen_unit hn e; simp [z] at m
    exact Complex.ofReal_ne_zero.mpr (mt (mass_zero _).mp hn)
  apply ne
  rcases cross_coeff hn e no t plus with h|h <;>
    rcases cross_coeff hn e t' (s.off t') minus with i|i <;>
    rw [h,i] at k
  · linear_combination -k/2
  · linear_combination -k/3
  · linear_combination -k/3
  · linear_combination -k/4

end
end AbelPauli
#print axioms AbelPauli.cross_mode
