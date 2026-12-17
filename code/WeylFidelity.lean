import WeylProject

/- The supremum used to define the distance is attained, even
though normalized representatives can have arbitrary global phase. -/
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

open PauliLine Real

def amplitude {A : Type} [Fintype A] (f : A → ℂ) : ℂ := ((√(mass f)) : ℂ)
def normalize {A : Type} [Fintype A] (f : A → ℂ) := (amplitude f)⁻¹ • f

omit [AddCommGroup X] [Module (ZMod p) X] in
theorem amp_sq (f : X → ℂ) : ‖amplitude f‖^2 = mass f := by
  rw [amplitude,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt (mass_nonneg f)]

omit [AddCommGroup X] [Module (ZMod p) X] in
theorem amp_ne (h : f≠0) : amplitude f≠0 := by
  intro k
  have e := amp_sq f
  rw [k,norm_zero,zero_pow (by decide : 2≠0)] at e
  exact h ((mass_zero _).mp e.symm)

omit [AddCommGroup X] [Module (ZMod p) X] in
theorem restore (f : X → ℂ) : amplitude f • normalize f=f := by
  by_cases h : f=0
  · simp [h,normalize]
  exact smul_inv_smul₀ (amp_ne h) _

omit [AddCommGroup X] [Module (ZMod p) X] in
theorem unit (h : f ≠ 0) : mass (normalize f)=1 := by
  rw [normalize,mass_scale,norm_inv,inv_pow,amp_sq]
  exact inv_mul_cancel₀ (mt (mass_zero _).mp h)

theorem scale_ray (odd : (2:F)≠0) (h : Ray p f) {c : ℂ} (hc : c ≠ 0) : Ray p (c • f) :=
  ((Gauss.Form.const p c).mul (Gauss.Form.of_stabilizer (of_ray odd h))).to_ray
    odd (smul_ne_zero hc h.1)

variable (p) in
def overlaps (f : X → ℂ) : Set ℝ :=
  {a | ∃ g, Ray p g ∧ mass g=1 ∧ ‖bracket f g‖^2=a}
variable (p) in
def best (f : X → ℂ) := sSup (overlaps p f)
variable (p) in
def distance (f : X → ℂ) := 1-best p f

omit [Fintype X] in
theorem finite_values (odd : (2:F)≠0) (h : Ray p g) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ t : X → Option F,
      g=c • (fun x => (t x).elim (0:ℂ) (fun z => χ z)) := by
  obtain ⟨o,ho⟩ := Function.ne_iff.mp h.1
  change g o ≠ 0 at ho
  have e (x : X) : ∃ t : Option F, g x = g o*t.elim (0:ℂ) (fun z => χ z) := by
    by_cases hn : g x=0
    · exact ⟨none,by simp [hn]⟩
    have hm : x-o ∈ shifts p g := (orbit h o ho _).mp (by simpa using hn)
    obtain ⟨r,hr⟩ := phase odd o ho ⟨x-o,hm⟩
    exact ⟨some r,by simpa using hr⟩
  choose t ht using e
  exact ⟨g o,ho,t,funext ht⟩

theorem attained (odd : (2:F)≠0) (f : X → ℂ) : IsGreatest (overlaps p f) (best p f) := by
  let r (t : X → Option F) := fun x => (t x).elim (0:ℂ) (fun z => χ z)
  let U (t : X → Option F) := ‖bracket f (r t)‖^2/mass (r t)
  have hf : (overlaps p f).Finite := by
    refine (Set.finite_range U).subset ?_
    rintro a ⟨g,hg,hu,rfl⟩
    obtain ⟨c,_,t,e⟩ := finite_values odd hg
    change g = c • r t at e
    refine ⟨t,?_⟩
    rw [e,bracket_scale,norm_mul,mul_pow]
    rw [e,mass_scale] at hu
    have ne : mass (r t) ≠ 0 := by intro k; simp [k] at hu
    unfold U
    rw [div_eq_iff ne]
    linear_combination -‖bracket f (r t)‖^2*hu
  have hn : hf.toFinset.Nonempty := by
    have hh : Ray p (fun _ : X => normal X) :=
      (Gauss.Form.const p _).to_ray odd (fun e => normal_ne _ (congrFun e 0))
    exact ⟨_,hf.mem_toFinset.mpr ⟨_,hh,by rw [mass_re,level]; rfl,rfl⟩⟩
  obtain ⟨a,ha,hs⟩ := exists_max_image _ id hn
  have h : IsGreatest (overlaps p f) a :=
    ⟨hf.mem_toFinset.mp ha,fun b hb => hs b (hf.mem_toFinset.mpr hb)⟩
  rwa [best,h.csSup_eq]

theorem best_nn (odd : (2:F)≠0) (f : X → ℂ) : 0 ≤ best p f := by
  obtain ⟨g,_,_,e⟩ := (attained odd f).1
  rw [← e]; exact sq_nonneg _

theorem best_bound (odd : (2:F)≠0) (f : X → ℂ) {g : X → ℂ}
    (h : Ray p g) : ‖bracket f g‖^2 ≤ best p f*mass g := by
  have he := (attained odd f).2 (show ‖bracket f (normalize g)‖^2 ∈ overlaps p f from
    ⟨_,scale_ray odd h (inv_ne_zero (amp_ne h.1)),unit h.1,rfl⟩)
  calc
    _ = ‖bracket f (amplitude g • normalize g)‖^2 := by rw [restore]
    _ ≤ _ := by
      rw [bracket_scale,norm_mul,mul_pow,amp_sq,mul_comm]
      exact mul_le_mul_of_nonneg_right he (mass_nonneg _)

theorem distance_nn (odd : (2:F)≠0) (hf : mass f=1) : 0 ≤ distance p f := by
  obtain ⟨g,_,hu,t⟩ := (attained odd f).1
  rw [distance,← t]
  exact sub_nonneg.mpr ((cauchy f g).trans (by rw [hf,hu,mul_one]))

end
end Weyl
#print axioms Weyl.attained
