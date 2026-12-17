import AbelDiagonal
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Postselect
local notation "χ" => (ZMod.stdAddChar : Dual Bit)

theorem bit_sign : χ 1 = -1 := by
  have ne : χ 1 ≠ 1 := by
    intro t
    exact one_ne_zero (ZMod.injective_stdAddChar (t.trans (AddChar.map_zero_eq_one _).symm))
  have k : (χ 1 -1)*(χ 1 +1)=0 := by
    rw [sub_mul,one_mul,mul_add,mul_one,← AddChar.map_add_eq_mul,
      show (1:Bit)+1=0 by decide,AddChar.map_zero_eq_one,add_comm (1:ℂ),sub_self]
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp k).resolve_left (sub_ne_zero.mpr ne))

theorem sparse_bit {f : Bit → ℂ} (hn : f≠0) {i : Bit} (hi : f i=0) : Ray f := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  change f x≠0 at hx
  have ne : x≠i := by rintro rfl;exact hx hi
  have k : f=f x • point x := by
    funext y
    by_cases h : y=x
    · simp [point,h]
    have hy : y=i := (show ∀ y x i : Bit, y≠x → x≠i → y=i by decide) _ _ _ h ne
    simp [point,hy,hi,Ne.symm ne]
  exact k.symm ▸ (ray_point x).scale hx

theorem fourth_bit {f : Bit → ℂ} (hn : f≠0) (e : f 0^4=f 1^4) : Ray f := by
  by_cases ha : f 0=0
  · exact sparse_bit hn ha
  by_cases hb : f 1=0
  · exact sparse_bit hn hb
  let a := f 1/f 0
  have c : a^2*a^2=1 := by
    rw [← pow_add,show 2+2=4 from rfl]
    unfold a
    rw [div_pow,e,div_self (pow_ne_zero _ hb)]
  apply full_ray hn
  intro x
  rcases bits x with rfl|rfl
  · exact ⟨0,(modes _).zero_mem⟩
  refine ⟨bitChar _ c,a,div_ne_zero hb ha,?_⟩
  funext y
  rcases bits y with rfl|rfl
  · simp [shift,a,ha]
  simp [shift,bitChar,a,show (1:Bit)+1=0 by decide]
  field_simp

theorem bit_magic {f : Bit → ℂ} (hn : f≠0) :
    ¬Ray f ↔ f 0^5*f 1-f 0*f 1^5≠0 := by
  have e : f 0^5*f 1-f 0*f 1^5=f 0*f 1*(f 0^4-f 1^4) := by ring
  rw [e]
  constructor
  · intro r
    exact mul_ne_zero (mul_ne_zero (fun t => r (sparse_bit hn t)) (fun t => r (sparse_bit hn t)))
      (sub_ne_zero.mpr (fun t => r (fourth_bit hn t)))
  intro t h
  obtain ⟨k,l⟩ := mul_ne_zero_iff.mp t
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp k
  have i := h.flat_phase (by rw [ZMod.card]; decide) a b
  rw [ZMod.card,phaseOrder,if_pos rfl] at i
  exact l (sub_eq_zero.mpr i)

end
end AbelPauli
#print axioms AbelPauli.bit_magic
#print axioms AbelPauli.bit_sign
