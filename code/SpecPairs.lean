import SpecCharacter
import SynthSkew
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace Spectral
variable {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    {I J : Type} [Fintype I] [Fintype J] {A : Matrix N N ℂ} {B : Matrix M N ℂ}
variable {a : A.IsHermitian}

def latitude (t : Character p a) := (ev t (central A (root_R p))).im

theorem flip_sign (t : Character p a) : latitude (flip t)= -latitude t :=
  Complex.conj_im _

theorem nonreal (t : Character p a) : latitude t≠0 := by
  let Z := central A (root_R p)
  have v : (Z-dagger a Z)*central A (skew_inv p)=1 := by
    apply Subtype.ext
    change (algebraMap ℂ (Matrix N N ℂ) (root p)-(algebraMap ℂ _ (root p))ᴴ)*
      algebraMap ℂ _ (skew p)⁻¹=1
    rw [scalar_star,← map_sub,← map_mul,← show skew p=root p-conj (root p) from rfl,mul_inv_cancel₀ (skew_ne p),map_one]
  have w := congrArg (ev t) v
  intro h
  have c : conj (ev t Z)=ev t Z := by
    apply Complex.ext
    · rfl
    change -(ev t Z).im=(ev t Z).im
    change (ev t Z).im=0 at h
    rw [h,neg_zero]
  rw [(ev t).map_mul,(ev t).map_sub,ev_star,c,sub_self,zero_mul,map_one] at w
  exact zero_ne_one w

def Upper (p : ℕ) [Fact p.Prime] {A : Matrix N N ℂ} (a : A.IsHermitian) :=
  {t : Character p a // 0<latitude t}

def value (t : Upper p a) : pencil p A →+* ℂ := ev t.val

theorem images (t : Character p a) : ∃ x : Upper p a,t=x.val ∨ t=flip x.val := by
  rcases (nonreal t).lt_or_gt with u|u
  · exact ⟨⟨flip t,by rw [flip_sign];exact neg_pos.mpr u⟩,Or.inr (flip_twice t).symm⟩
  exact ⟨⟨t,u⟩,Or.inl rfl⟩

theorem finite_upper (b : Basis I (D p) (pencil p A)) : Finite (Upper p a) := by
  letI : Finite (Character p a) := finite_char b
  exact Finite.of_injective _ (Subtype.val_injective (p:=fun t : Character p a => 0<latitude t))

def bothSigns : Upper p a ⊕ Upper p a → Character p a :=
  Sum.elim (fun t => t.val) (fun t => flip t.val)

theorem disjoint (x y : Upper p a) : x.val ≠ flip y.val := by
  intro e
  have t := x.property
  rw [e,flip_sign] at t
  exact (not_lt.mpr y.property.le) (neg_pos.mp t)

theorem signs_injective : Function.Injective (bothSigns (p:=p) (a:=a)) := by
  rintro (x|x) (y|y) e
  · exact congrArg Sum.inl (Subtype.ext e)
  · exact (disjoint x y e).elim
  · exact (disjoint y x e.symm).elim
  · change flip x.val=flip y.val at e
    have v := congrArg flip e
    rw [flip_twice,flip_twice] at v
    exact congrArg Sum.inr (Subtype.ext v)

theorem upper_bound [Fintype (Upper p a)] (b : Basis I (D p) (pencil p A)) :
    finrank ℝ (Upper p a → ℂ) ≤ finrank ℝ (I → ℝ) := by
  have v := hom_card b (ev ∘ (bothSigns (p:=p) (a:=a))) (ev_inj.comp signs_injective)
  rw [Fintype.card_sum] at v
  rw [Module.finrank_pi,Module.finrank_pi_fintype,Complex.finrank_real_complex]
  simp only [sum_const,card_univ,smul_eq_mul]
  omega

end Spectral

end
end Synthesis
#print axioms Synthesis.Spectral.nonreal
#print axioms Synthesis.Spectral.upper_bound
