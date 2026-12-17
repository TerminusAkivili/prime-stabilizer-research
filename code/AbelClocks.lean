import AbelStopping
import AbelTests
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Descent
variable {s : X →+ Y} {n p b : ℕ}
def clockHom (s : X →+ Y) : Dual Y →+ Label X where
  toFun c := (0,c.compAddMonoidHom s)
  map_zero' := rfl
  map_add' _ _ := by exact Prod.ext (zero_add _).symm rfl

abbrev clocks (s : X →+ Y) := (clockHom s).range

omit [Fintype X] [Fintype Y] in
theorem clocks_iso (s : X →+ Y) : clocks s ≤ perp (clocks s) := by
  rintro _ ⟨c,rfl⟩ _ ⟨e,rfl⟩
  simp [skew,clockHom]

omit [Fintype X] [Fintype Y] in
theorem clocks_p (e : ∀ y:Y,p • y=0) : ∀ x:clocks s,p • x=0 := by
  rintro ⟨_,c,rfl⟩
  apply Subtype.ext
  change p • clockHom s c=0
  rw [← map_nsmul,char_power e,map_zero]

def dualRange (on : Function.Surjective s) : Dual Y ≃ clocks s :=
  Equiv.ofBijective (clockHom s).rangeRestrict (by
    refine ⟨?_,AddMonoidHom.rangeRestrict_surjective _⟩
    intro c a h
    have t : c.compAddMonoidHom s=a.compAddMonoidHom s := congrArg Prod.snd (congrArg Subtype.val h)
    ext y : 1
    obtain ⟨x,rfl⟩ := on y
    exact DFunLike.congr_fun t x)

theorem clock_coeff (s : X →+ Y) (c : Dual Y) (f : X → ℂ) :
    coeff f (clockHom s c) = ∑ i, c i*(prob s f i:ℂ) := by
  simp only [prob_sum,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_zero,apply_ite
    Complex.ofReal, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]
  change conj (f x)*(c (s x)*f (x+0)) = _
  rw [add_zero,mul_left_comm,Complex.conj_mul']

theorem clock_compare {H : AddSubgroup (Label X)} (k : Dual Y ≃ H)
    (e1 : ∀ c,(k c).val=clockHom s c) (l : Lift H) (hf : mass f=1) :
    l.A f = collision (law s hf) := by
  apply mul_left_cancel₀ (by positivity : (Fintype.card H:ℝ)≠0)
  have e : Fintype.card H=Fintype.card Y :=
    (Fintype.card_congr k.symm).trans AddChar.card_eq
  rw [Lift.A,l.collision,← Equiv.sum_comp k,e]
  simp only [e1,energy]
  change (∑ c,‖coeff f (clockHom s c)‖^2) =
    (Fintype.card Y:ℝ)*∑ i,prob s f i^2
  simp only [clock_coeff]
  rw [transform]
  simp only [mass,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem clock_collision (on : Function.Surjective s) (l : Lift (clocks s)) (hf : mass f=1) :
    l.A f = collision (law s hf) :=
  clock_compare (s:=s) (dualRange on) (fun _ => rfl) l hf

end
end AbelPauli
#print axioms AbelPauli.clocks_p
#print axioms AbelPauli.clock_collision
