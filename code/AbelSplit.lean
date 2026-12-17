import AbelPair
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

variable {F : X × Y → ℂ} {u : Label X} {v : Label Y}

def Split (F : X × Y → ℂ) :=
  ∀ u v, merge u v ∈ modes F → left Y u ∈ modes F ∧ right X v ∈ modes F

theorem split_of_one (h : ∀ u v, merge u v ∈ modes F → left Y u ∈ modes F) :
    Split F := by
  intro u v e
  exact ⟨h u v e,by simpa [merge] using (modes F).sub_mem e (h u v e)⟩

omit [Fintype X] in
theorem coprime_mem (M : AddSubgroup X) {x : X} {m n : ℕ} (h : m.Coprime n)
    (a : m • x=0) (b : n • x ∈ M) : x ∈ M := by
  let t := QuotientAddGroup.mk' M
  have d : addOrderOf (t x) ∣ m := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (by rw [← map_nsmul,a,map_zero])
  have e : addOrderOf (t x) ∣ n := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (by rw [← map_nsmul]; exact (QuotientAddGroup.eq_zero_iff _).mpr b)
  have k : addOrderOf (t x) ∣ 1 := h ▸ Nat.dvd_gcd d e
  have ne := addOrderOf_dvd_iff_nsmul_eq_zero.mp k
  rw [one_smul] at ne
  exact (QuotientAddGroup.eq_zero_iff _).mp ne

theorem coprime_split (h : (Fintype.card X).Coprime (Fintype.card Y)) : Split F := by
  apply split_of_one
  intro u v e
  apply coprime_mem _ h
  · rw [← map_nsmul,label_nsmul,map_zero]
  have t := (modes F).nsmul_mem e (Fintype.card Y)
  rwa [merge,smul_add,← map_nsmul (right (Y:=Y) X),label_nsmul,map_zero,add_zero] at t

def lhs (F : X × Y → ℂ) := (modes F).comap (left Y)
def rhs (F : X × Y → ℂ) := (modes F).comap (right X)

theorem Split.lhs (s : Split F) (h : Ray F) : perp (lhs F)=lhs F := by
  apply le_antisymm
  · intro v hv
    apply h.2
    rw [mem_perp]
    rintro w hw
    obtain ⟨a,b,rfl⟩ := unmerge w
    rw [skew_left]
    exact (mem_perp.mp hv) _ (s a b hw).1
  · intro u hu v hv
    have e := commuting h.1 (show left Y v ∈ modes F from hv) (show left Y u ∈ modes F from hu)
    simpa [skew,left] using e

theorem Split.rhs (s : Split F) (h : Ray F) : perp (rhs F)=rhs F := by
  apply le_antisymm
  · intro v hv
    apply h.2
    rw [mem_perp]
    rintro w hw
    obtain ⟨a,b,rfl⟩ := unmerge w
    rw [skew_right]
    exact (mem_perp.mp hv) _ (s a b hw).2
  · intro u hu v hv
    have e := commuting h.1 (show right X v ∈ modes F from hv) (show right X u ∈ modes F from hu)
    simpa [skew,right] using e

theorem lhs_le (F : X × Y → ℂ) (y : Y) : lhs F ≤ modes (column F y) := by
  rintro u ⟨a,ha,e⟩
  exact ⟨a,ha,left_eigen.mp e y⟩

theorem rhs_le (F : X × Y → ℂ) (x : X) : rhs F ≤ modes (row F x) := by
  rintro v ⟨a,ha,e⟩
  exact ⟨a,ha,right_eigen.mp e x⟩

theorem Split.factor (s : Split F) (h : Ray F) :
    ∃ (a : X → ℂ) (b : Y → ℂ), Ray a ∧ Ray b ∧ F=pair a b := by
  obtain ⟨⟨x,y⟩,t⟩ := Function.ne_iff.mp h.1
  change F (x,y)≠0 at t
  have ne : row F x≠0 := fun e => t (congrFun e y)
  have hn : column F y≠0 := fun e => t (congrFun e x)
  have r := ray_of_lagrangian ne (s.rhs h) (rhs_le F x)
  have q := ray_of_lagrangian hn (s.lhs h) (lhs_le F y)
  refine ⟨column F y,(F (x,y))⁻¹ • row F x,q,r.scale (inv_ne_zero t),?_⟩
  funext z
  obtain ⟨a,e⟩ : ∃ a : ℂ, row F z.1 = a • row F x := by
    refine one_line (s.rhs h) ne (rhs_le F x) ?_
    rintro v ⟨b,_,eq⟩ c hc
    have u := right_eigen.mp eq
    rw [← scalar_unique ne ((u x).symm.trans hc)]
    exact u _
  have t1 := congrFun e y
  have t2 := congrFun e z.2
  change F (z.1,y) = a*F (x,y) at t1
  change F z = a*F (x,z.2) at t2
  simp only [pair,column,row,Pi.smul_apply,smul_eq_mul,t1,t2]
  field_simp

end
end AbelPauli
#print axioms AbelPauli.coprime_split
#print axioms AbelPauli.Split.factor
