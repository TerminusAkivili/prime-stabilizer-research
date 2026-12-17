import SpecEigen
import SpecCount
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace Spectral
variable {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    {I J : Type} [Fintype I] [Fintype J] {A : Matrix N N ℂ} {B : Matrix M N ℂ}

def Character (p : ℕ) [Fact p.Prime] {A : Matrix N N ℂ} (a : A.IsHermitian) :=
  {σ : pencil p A →+* ℂ // ∀ T,σ (dagger a T)=conj (σ T)}

variable {a : A.IsHermitian}

def ev (t : Character p a) : pencil p A →+* ℂ := t.val

theorem ev_inj : Function.Injective (ev (p:=p) (a:=a)) := fun _ _ => Subtype.ext

theorem ev_star (t : Character p a) (T : pencil p A) :
    ev t (dagger a T)=conj (ev t T) := t.property _

def flip (t : Character p a) : Character p a :=
  ⟨(starRingEnd ℂ).comp (ev t),fun T => congrArg conj (ev_star t T)⟩

theorem flip_eval (t : Character p a) (T : pencil p A) : ev (flip t) T=conj (ev t T) := rfl

theorem flip_twice (t : Character p a) : flip (flip t)=t :=
  ev_inj (RingHom.ext fun _ => starRingEnd_self_apply _)

theorem finite_char (b : Basis I (D p) (pencil p A)) : Finite (Character p a) := by
  letI := hom_finite b
  exact Finite.of_injective ev ev_inj

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 440000 in
theorem eigen_character (h : InRing p A) (a : A.IsHermitian) (σ : Place p) (i : N) :
    ∃ t : Character p a,∀ T,place h σ T *ᵥ spectral h a σ i=ev t T • spectral h a σ i := by
  let v := spectral h a σ i
  have n : v≠0 := spectral_ne h a σ i
  choose f u w using spectral_acts h a σ i
  have cancel := smul_left_injective ℂ n
  let t : pencil p A →+* ℂ := {
    toFun := f
    map_zero' := cancel (by change f 0 • v=(0:ℂ) • v;rw [← u,map_zero,zero_mulVec,zero_smul])
    map_one' := cancel (by change f 1 • v=(1:ℂ) • v;rw [← u,map_one,one_mulVec,one_smul])
    map_add' x y := cancel (by
      change f (x+y) • v=(f x+f y) • v
      rw [← u,(place h σ).map_add,add_mulVec,u,u,add_smul])
    map_mul' x y := cancel (by
      change f (x*y) • v=(f x*f y) • v
      rw [← u,map_mul,← mulVec_mulVec,u,mulVec_smul,u,smul_smul,mul_comm]) }
  have e (T) : t (dagger a T)=conj (t T) := by
    apply cancel
    exact (u _).symm.trans ((congrArg (· *ᵥ v) (place_star h a σ T)).trans (w T))
  exact ⟨⟨t,e⟩,u⟩

end Spectral

end
end Synthesis
#print axioms Synthesis.Spectral.finite_char
#print axioms Synthesis.Spectral.eigen_character
