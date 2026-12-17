import AbelCollision
import WeylFidelity
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
open Weyl (normalize restore amp_sq amp_ne unit amplitude residual diff_bound)

omit [AddCommGroup X] in
theorem nz (h : mass f = 1) : f ≠ 0 := by
  intro e
  rw [(mass_zero _).mpr e] at h
  exact zero_ne_one h

theorem Ray.scale (h : Ray f) {c : ℂ} (hc : c ≠ 0) : Ray (c • f) := by
  apply ray_of_lagrangian (smul_ne_zero hc h.1) h.self_dual
  intro u hu
  obtain ⟨a,ha,t⟩ := hu
  exact ⟨a,ha,by rw [shift_scale,t,smul_comm]⟩

theorem Ray.normal (h : Ray f) : Ray (normalize f) := h.scale (inv_ne_zero (amp_ne h.1))

theorem some_ray (X : Type) [AddCommGroup X] [Fintype X] :
    ∃ g : X → ℂ, Ray g ∧ mass g=1 := by
  obtain ⟨L,_,hl⟩ := lagrangian (X:=X) (H:=⊥) bot_le
  obtain ⟨g,hg,e⟩ := joint_vector (le_of_eq hl.symm)
  exact ⟨_,(ray_of_lagrangian hg hl e).normal,unit hg⟩

def overlaps (f : X → ℂ) := {a : ℝ | ∃ g, Ray g ∧ mass g=1 ∧ ‖bracket f g‖^2=a}
def best (f : X → ℂ) := sSup (overlaps f)
def dist (f : X → ℂ) := 1 - best f
abbrev Lag (X : Type) [AddCommGroup X] :=
  {H : AddSubgroup (Label X) // perp H = H}

theorem attained (f : X → ℂ) : IsGreatest (overlaps f) (best f) := by
  let l (H : Lag X) := Classical.choice (has_lift (le_of_eq H.property.symm))
  let F (i : Σ H : Lag X, Dual H.val) := mass ((l i.1).proj i.2 f)
  have hf : (overlaps f).Finite := by
    refine (Set.finite_range F).subset ?_
    rintro a ⟨g,hg,hu,rfl⟩
    let H : Lag X := ⟨modes g,hg.self_dual⟩
    obtain ⟨w,t⟩ := (l H).on_ray f hg.self_dual hg le_rfl hu
    exact ⟨⟨H,w⟩,t.symm⟩
  have hn : hf.toFinset.Nonempty := by
    obtain ⟨g,hg,hu⟩ := some_ray X
    exact ⟨_,hf.mem_toFinset.mpr ⟨g,hg,hu,rfl⟩⟩
  obtain ⟨a,ha,hs⟩ := exists_max_image _ id hn
  have h : IsGreatest (overlaps f) a :=
    ⟨hf.mem_toFinset.mp ha,fun b hb => hs b (hf.mem_toFinset.mpr hb)⟩
  rwa [best,h.csSup_eq]

theorem best_nn (f : X → ℂ) : 0 ≤ best f := by
  obtain ⟨_,_,_,rfl'⟩ := (attained f).1
  exact rfl' ▸ sq_nonneg _

theorem best_bound (f : X → ℂ) (hg : Ray g) : ‖bracket f g‖^2 ≤ best f * mass g := by
  have h := (attained f).2 (show ‖bracket f (normalize g)‖^2 ∈ overlaps f from
    ⟨_,hg.normal,unit hg.1,rfl⟩)
  conv_lhs => rw [← restore g]
  rw [bracket_scale,norm_mul,mul_pow,amp_sq,mul_comm]
  exact mul_le_mul_of_nonneg_right h (mass_nonneg g)

theorem dist_range (hf : mass f=1) : 0 ≤ dist f ∧ dist f ≤ 1 := by
  obtain ⟨g,_,hu,e⟩ := (attained f).1
  constructor
  · unfold dist
    rw [← e]
    exact sub_nonneg.mpr ((Fidelity.cauchy _ _).trans (by rw [hu,hf,one_mul]))
  · exact sub_le_self _ (best_nn _)

theorem ray_iff (hf : mass f=1) : dist f = 0 ↔ Ray f := by
  refine ⟨fun h => ?_,fun h => le_antisymm ?_ (dist_range hf).1⟩
  · obtain ⟨g,hg,hu,e⟩ := (attained f).1
    have t := residual hu f
    rw [← bracket_symm f g,RCLike.norm_conj,e,hf] at t
    have he := sub_eq_zero.mp ((mass_zero _).mp (t.trans h))
    rw [bracket_symm] at he
    have hn : bracket g f ≠ 0 := by
      intro k
      rw [k,zero_smul] at he
      exact nz hf he
    rw [he]
    exact hg.scale hn
  have hi := best_bound f h
  rw [bracket_self,hf,Complex.ofReal_one,norm_one,one_pow,mul_one] at hi
  exact sub_nonpos.mpr hi

variable {H : AddSubgroup (Label X)}

theorem Lift.weight (l : Lift H) (h : perp H = H) (f : X → ℂ) (w : Dual H) :
    mass (l.proj w f) ≤ best f := by
  by_cases hn : l.proj w f = 0
  · rw [(mass_zero _).mpr hn]; exact best_nn _
  have e := ray_of_lagrangian hn h (le_sup_right.trans (l.labels w f hn))
  have t := best_bound f e
  rw [l.spectral_weight,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq] at t
  exact le_of_mul_le_mul_right t ((mass_nonneg _).lt_of_ne (Ne.symm (mt (mass_zero _).mp hn)))

theorem Lift.bound (l : Lift H) (h : perp H = H) (hf : mass f=1) :
    (∑ u : H, energy f u) ≤ best f * Fintype.card X := by
  have t : (∑ w, mass (l.proj w f)^2) ≤ best f := by
    have e := sum_le_sum (s:=univ) (fun w _ => mul_le_mul_of_nonneg_right
      (l.weight h f w) (mass_nonneg (l.proj w f)))
    rw [← mul_sum,l.total,hf,mul_one] at e
    simpa only [sq] using e
  rw [← l.collision,self_size h,mul_comm]
  exact mul_le_mul_of_nonneg_right t (Nat.cast_nonneg _)

end
end AbelPauli
#print axioms AbelPauli.attained
#print axioms AbelPauli.ray_iff
#print axioms AbelPauli.Lift.bound
