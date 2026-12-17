import WeylGap

/- A maximal commuting set is its own commutant. Completeness of
the displacement operators then forces every nonzero simultaneous
eigenvector to span a joint eigenline. -/
open Finset RankTransfer RegisterPath ComplexConjugate Fidelity
open scoped Classical
namespace Weyl
noncomputable section
attribute [local instance] Gauss.dualFinite
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [Fintype X]
    [AddCommGroup Y] [Module (ZMod p) Y] [Fintype Y] {f g : X → ℂ}

open PauliLine
variable {H : Finset (Label p X)}

def Maximal (H : Finset (Label p X)) : Prop :=
  ∀ u : Label p X, u ∈ H ↔ ∀ v ∈ H, v.2 u.1 = u.2 v.1

def Eigen (H : Finset (Label p X)) (f : X → ℂ) :=
  ∀ u ∈ H, ∃ a : ℂ, a ≠ 0 ∧ shift u f = a • f

variable (p) in
theorem extend (hf : mass f=1) :
    ∃ H : Finset (Label p X), Maximal H ∧
      ∀ u, 1-gap p < energy f u → u ∈ H := by
  let s : Finset (Label p X) := univ.filter (fun u => 1-gap p < energy f u)
  let T : Finset (Finset (Label p X)) :=
    univ.filter (fun R => s ⊆ R ∧ ∀ u ∈ R, ∀ v ∈ R, v.2 u.1=u.2 v.1)
  have hT : s ∈ T := by
    exact mem_filter.mpr ⟨mem_univ _,Subset.rfl,fun _ hu _ hv =>
      high_commute hf (mem_filter.mp hu).2 (mem_filter.mp hv).2⟩
  obtain ⟨H,m,h⟩ := exists_max_image T Finset.card ⟨_,hT⟩
  obtain ⟨hs,k⟩ := (mem_filter.mp m).2
  refine ⟨H,?_,fun u hu => hs (mem_filter.mpr ⟨mem_univ _,hu⟩)⟩
  intro u
  refine ⟨k u,?_⟩
  intro he
  by_contra hu
  apply (not_lt.mpr (h (insert u H) ?_)) (card_lt_card (ssubset_insert hu))
  refine mem_filter.mpr ⟨mem_univ _,hs.trans (subset_insert _ _),?_⟩
  intro x hx y hy
  rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
  · rfl
  · exact he y hy'
  · exact (he x hx').symm
  · exact k _ hx' _ hy'

omit [Fintype X] in
theorem Maximal.zero (hm : Maximal H) : 0 ∈ H :=
  (hm _).mpr (by intro v _; simp)

omit [Fintype X] in
theorem Maximal.add (hm : Maximal H) {u v : Label p X} (hu : u∈H) (hv : v∈H) : u+v∈H := by
  refine (hm _).mpr (fun w hw => ?_)
  simp [(hm _).mp hu _ hw,(hm _).mp hv _ hw]

omit [Fintype X] in
theorem Maximal.sub (hm : Maximal H) {u v : Label p X} (hu : u∈H) (hv : v∈H) : u-v∈H := by
  refine (hm _).mpr (fun w hw => ?_)
  simp [(hm _).mp hu _ hw,(hm _).mp hv _ hw]

theorem Maximal.line (hm : Maximal H) (hf : Eigen H f) (hn : f ≠ 0) : Ray p f := by
  refine ⟨hn,?_⟩
  intro g j
  let a := bracket f g/(mass f:ℂ)
  let r := g-a • f
  have h0 : mass f ≠ 0 := mt (mass_zero _).mp hn
  have hz : bracket f r = 0 := by
    have e : bracket f r = bracket f g - bracket f (a • f) := by
      simp [r,bracket,mul_sub,sum_sub_distrib]
    rw [e,bracket_scale,bracket_self,sub_eq_zero]
    exact (div_mul_cancel₀ _ (by exact_mod_cast h0)).symm
  have kill (v : Label p X) : bracket f (shift v r) = 0 := by
    have eig (u : Label p X) (hu : u ∈ H) :
        ∃ c : ℂ, shift u f = c • f ∧ shift u r = c • r := by
      obtain ⟨c,hc,e⟩ := hf u hu
      refine ⟨c,e,?_⟩
      rw [show r=g-a • f from rfl,shift_sub,shift_scale,e,(joint_iff.mp j) u c hc e,
        smul_sub,smul_comm a]
    by_contra no
    have hv : v∈H := (hm v).mpr (fun u hu => by
      obtain ⟨c,e,t⟩ := eig u hu
      exact (commutes hn e t no).symm)
    obtain ⟨c,_,h⟩ := eig v hv
    exact no (by rw [h,bracket_scale,hz,mul_zero])
  have e := parseval p f r
  simp only [kill,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    sum_const_zero] at e
  have hr := (mul_eq_zero.mp e.symm).resolve_left
    (by exact_mod_cast (Fintype.card_pos (α:=X)).ne')
  exact ⟨a,sub_eq_zero.mp ((mass_zero _).mp ((mul_eq_zero.mp hr).resolve_left h0))⟩

theorem Eigen.card_le (hf : Eigen H f) (hn : f ≠ 0) :
    (H.card:ℝ) ≤ Fintype.card X := by
  have h0 : 0 < mass f := (mass_nonneg _).lt_of_ne (Ne.symm (mt (mass_zero _).mp hn))
  have e (u : Label p X) (hu : u∈H) : ‖bracket f (shift u f)‖^2 = mass f * mass f := by
    obtain ⟨c,_,h⟩ := hf u hu
    rw [h,bracket_scale,bracket_self,norm_mul,mul_pow,eigen_unit hn h,one_mul,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,sq]
  apply le_of_mul_le_mul_right _ (mul_pos h0 h0)
  rw [← parseval p f f,← nsmul_eq_mul,← sum_const]
  exact (sum_congr rfl (fun u hu => (e u hu).symm)).le.trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))

end
end Weyl
#print axioms Weyl.Maximal.line
#print axioms Weyl.Eigen.card_le
