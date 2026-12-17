import SynthSeparate
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
    [AddCommGroup Z] [Fintype Z] {f g : X → ℂ} {A : Op X Y} {B : Op Y Z}
    {u : Label X}
open Postselect (Triple cubic)
open RegisterPath (normal normal_sq normal_ne)
open Planar (cubicUnit unit_cubic)
variable {s : Bench p} {I J : Type} [Fintype I] [Fintype J]
    {F : s.Θ → I → Op X Y} {G : s.Θ → J → Op Y Z}
variable {c : X → ℂ} {t : Y → ℂ} {a₀ : Y} {all : Bool}

/-- The protocol acts on rays. In particular the existence proof may use
unnormalized catalysts and an arbitrary nonzero rescaling of the target. -/
theorem Protocol.rays (h : Protocol s c t all) (a : z≠0) (b : w≠0) :
    Protocol s (z • c) (w • t) all := by
  obtain ⟨n,I,i,F,D,k,u,v⟩ := h
  refine ⟨n,I,i,F,D,k,fun g θ i => ?_,fun θ => ⟨?_,?_⟩⟩
  · obtain ⟨y,e⟩ := u g θ i
    exact ⟨y,by rw [map_smul,e,right_scale]⟩
  · intro j r
    obtain ⟨q,e⟩ := (v θ).1 j r
    refine ⟨q/w,?_⟩
    rw [map_smul,e,pair_scale,smul_smul,smul_smul]
    congr 1;field_simp
  obtain ⟨j,r,l⟩ := (v θ).2
  exact ⟨j,r,by rw [map_smul];exact smul_ne_zero a l⟩

theorem protocol_rays (a : z≠0) (b : w≠0) :
    Protocol s (z • c) (w • t) all ↔ Protocol s c t all := by
  refine ⟨fun h => ?_,fun h => h.rays a b⟩
  simpa only [inv_smul_smul₀ a,inv_smul_smul₀ b] using h.rays (inv_ne_zero a) (inv_ne_zero b)

theorem Protocol.normalized (a : c≠0) (b : t≠0) :
    Protocol s (Weyl.normalize c) (Weyl.normalize t) all ↔ Protocol s c t all :=
  protocol_rays (inv_ne_zero (Weyl.amp_ne a)) (inv_ne_zero (Weyl.amp_ne b))

theorem Gate.distribution (h : Gate s A) (v : Preserves A) :
    ∃ (I : Type) (_ : Fintype I) (F : s.Θ → I → Op X Y) (d : s.Θ → I → ℂ),
      Net s F ∧ (∀ θ i,F θ i=d θ i • A) ∧ ∀ θ,∑ i,‖d θ i‖^2=1 := by
  obtain ⟨I,i,F,h,u⟩ := h
  choose d k using u
  refine ⟨I,i,F,d,h,k,fun θ => ?_⟩
  have t := (h.balanced θ).total (point 0)
  simpa only [k,LinearMap.smul_apply,mass_scale,v.mass,mass_point,mul_one] using t

theorem Gate.flag_mass {A : Op X (Y×Z)} (h : Gate s A) (v : Preserves A) :
    ∃ (I : Type) (_ : Fintype I) (F : s.Θ → I → Op X (Y×Z)),
      Net s F ∧ ∀ θ f y,∑ i,mass (rows y (F θ i f))=mass (rows y (A f)) := by
  obtain ⟨I,i,F,d,h,k,u⟩ := h.distribution v
  refine ⟨I,i,F,h,fun θ f y => ?_⟩
  simp only [k,LinearMap.smul_apply,map_smul,mass_scale,← sum_mul,u,one_mul]

end
end Synthesis
#print axioms Synthesis.protocol_rays
#print axioms Synthesis.Protocol.normalized
#print axioms Synthesis.Gate.flag_mass
