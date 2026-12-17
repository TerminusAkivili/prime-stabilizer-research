import AbelRank
open Finset RankTransfer AbelPauli ComplexConjugate
open scoped Classical BigOperators
namespace Binary
noncomputable section
local notation "B" => ZMod 2
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod 2) ℂ)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z] {f g : X → ℂ}

variable [Module (ZMod 2) X]

omit [Fintype X] in
theorem bit_sq (q : Dual X) (x : X) : (q x)^2=1 := by
  rw [← AddChar.map_nsmul_eq_pow,p_torsion 2,AddChar.map_zero_eq_one]

theorem square_ratio (h : Ray f) (o : X) (a : f o≠0) :
    ∃ (q : Dual X) (c : ℂ),∀ x,f x≠0 → f x ^ 2=c*q x := by
  let D (s : moves f) := f (o+s.val)^2/(f o)^2
  have key (s : moves f) (x : X) : f (x+s.val)^2=D s * (f x)^2 := by
    obtain ⟨u,⟨v,_,e⟩,t⟩ := s.property
    change u.1=s.val at t
    have z (y : X) : f (y+s.val)^2=v^2*f y^2 := by
      have k : u.2 y * f (y+u.1)=v*f y := congrFun e y
      rw [t] at k
      have r := congrArg (fun z : ℂ => z^2) k
      dsimp only at r
      rw [mul_pow,bit_sq,one_mul,mul_pow] at r
      exact r
    dsimp [D]
    rw [z,z o,mul_div_cancel_right₀ _ (pow_ne_zero 2 a)]
  let v : Dual (moves f) := {
    toFun := D
    map_zero_eq_one' := by simp [D,a]
    map_add_eq_mul' := by
      intro s t
      change f (o+(s.val+t.val))^2/(f o)^2=D s*D t
      rw [add_comm s.val,← add_assoc,key s,mul_div_assoc] }
  obtain ⟨q,k⟩ := AbelPauli.extend v
  refine ⟨q,(f o)^2*q (-o),fun x b => ?_⟩
  let s : moves f := ⟨x-o,h.diff a b⟩
  have r := key s o
  rw [show o+s.val=x from add_sub_cancel o x,← show q s.val=D s from k s] at r
  rw [r,mul_comm (q s.val),mul_assoc,← AddChar.map_add_eq_mul]
  change _*q (x-o)=_
  rw [sub_eq_neg_add]

end
end Binary
#print axioms Binary.bit_sq
#print axioms Binary.square_ratio
