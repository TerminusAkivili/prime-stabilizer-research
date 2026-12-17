import AbelUnseen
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

structure ExactDecoder (s : Code X) (A : Op X Y) : Prop where
  live : Live A
  support : s.supports A
  tested : checks A=s.group
  size : Fintype.card s.group*Fintype.card Y=Fintype.card X
  iso : ∀ f g,bracket (A f) (A g)=bracket f (s.proj g)

variable {s : Code X}

theorem Code.decoder (h : Live A) (m : s.supports A) (e : checks A=s.group)
    (k : Fintype.card s.group*Fintype.card Y=Fintype.card X) :
    ∃ z : ℂ,z≠0 ∧ ExactDecoder s (z • A) := by
  obtain ⟨c,hc,u⟩ := s.ratio m h e
  let z : ℂ := (Real.sqrt c : ℂ)⁻¹
  have n : z≠0 := inv_ne_zero (by exact_mod_cast (Real.sqrt_pos_of_pos hc).ne')
  have p : conj z*z*(c:ℂ)=1 := by
    rw [Complex.conj_mul',← Complex.ofReal_pow]
    have w : ‖z‖^2=c⁻¹ := by
      rw [norm_inv,inv_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hc.le]
    rw [w,Complex.ofReal_inv,inv_mul_cancel₀ (by exact_mod_cast hc.ne')]
  refine ⟨z,n,⟨h.safe.scale _,smul_ne_zero n h.ne⟩,?_,(scaled_checks _ _ n).trans e,k,?_⟩
  · intro f;rw [LinearMap.smul_apply,m f];rfl
  intro f g
  rw [LinearMap.smul_apply,LinearMap.smul_apply,bracket_scale_left,bracket_scale,u,
    ← mul_assoc,← mul_assoc,p,one_mul]

namespace ExactDecoder

theorem mass (d : ExactDecoder s A) (f : X → ℂ) :
    RankTransfer.mass (A f)=RankTransfer.mass (s.proj f) := by
  apply Complex.ofReal_injective
  rw [← bracket_self,d.iso,s.mass_at]

theorem reset (d : ExactDecoder s A) (f : X → ℂ) : adj A (A f)=s.proj f :=
  bracket_ext fun _ => (pairing _ _ _).trans (d.iso _ _)

theorem to_any (d : ExactDecoder s A) (v : Label Y) : ∃ u,links A u v :=
  d.live.to_any (d.tested.symm ▸ d.size) _

theorem cancel (d : ExactDecoder s A) (y : Y → ℂ) : A (adj A y)=y := by
  obtain ⟨a,_,_,n⟩ := d.live.witness
  refine orbit_ext n ?_
  intro v
  obtain ⟨u,t⟩ := d.to_any v
  obtain ⟨z,_,k⟩ := link_iff.mp t
  rw [k,bracket_scale,bracket_scale,d.iso,pairing',d.support]

theorem onto (d : ExactDecoder s A) : Function.Surjective A := fun y => ⟨_,d.cancel y⟩

theorem turn (d : ExactDecoder s A) (T : Clifford Y Z) :
    ExactDecoder s (T.map.toLinearMap.comp A) :=
  ⟨(d.live.turn T).1,fun f => congrArg T.map (d.support f),
    (d.live.turn T).2.trans d.tested,by rw [← T.size,d.size],fun f g =>
    (T.gram (A f) (A g)).trans (d.iso f g)⟩

end ExactDecoder

end
end AbelPauli
#print axioms AbelPauli.Code.decoder
#print axioms AbelPauli.ExactDecoder.cancel
#print axioms AbelPauli.ExactDecoder.turn
