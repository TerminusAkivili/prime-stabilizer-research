import TernaryFirst

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

open AbelPauli RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {k h : Fin r → V n} {s t : W r} {v x z : V n} {f g : W n → ℂ}
    {K : AddSubgroup (Label (W n))}

open Data

structure Initial where
  preset : Pay
  adapt : Pay
  at0 : ℕ
  atN : ℕ

def initial : ℕ → ℕ → Initial
  | 4,1 => ⟨⟨0,0,0,0,0⟩,⟨0,0,0,0,0⟩,0,0⟩
  | 4,2 => ⟨⟨486,486,0,0,0⟩,⟨486,486,0,0,0⟩,486,0⟩
  | 4,3 => ⟨⟨486,486,0,0,0⟩,⟨648,648,0,0,0⟩,0,324⟩
  | 4,4 => ⟨⟨486,486,0,0,0⟩,⟨810,810,0,0,0⟩,324,243⟩
  | 5,1 => ⟨⟨2916,2916,0,0,0⟩,⟨4860,4860,0,0,0⟩,0,2430⟩
  | 5,2 => ⟨⟨2916,2916,0,0,0⟩,⟨3402,3402,0,0,0⟩,3402,0⟩
  | 5,3 => ⟨⟨2916,2916,0,0,0⟩,⟨4374,4374,0,0,0⟩,0,2187⟩
  | 5,4 => ⟨⟨2916,2916,0,0,0⟩,⟨4860,4860,0,0,0⟩,1944,1458⟩
  | 5,5 => ⟨⟨2916,2916,0,0,0⟩,⟨4860,4860,0,0,0⟩,1458,1701⟩
  | 6,1 => ⟨⟨17496,17496,0,0,0⟩,⟨29160,29160,0,0,0⟩,0,14580⟩
  | 6,2 => ⟨⟨19926,19440,6804,3402,3402⟩,⟨37746,36936,13608,13608,13608⟩,23166,7290⟩
  | 6,3 => ⟨⟨19926,17496,6804,3402,3402⟩,⟨39852,39852,22680,22680,22680⟩,7290,16281⟩
  | 6,4 => ⟨⟨19926,19440,6804,3402,3402⟩,⟨39852,39852,30618,28350,28350⟩,16038,11907⟩
  | 6,5 => ⟨⟨19926,19440,6804,3402,3402⟩,⟨39852,39852,30618,28350,28350⟩,11664,14094⟩
  | 6,6 => ⟨⟨19926,19440,6804,3402,3402⟩,⟨40338,40338,30618,30618,30618⟩,14094,13122⟩
  | _,_ => ⟨Pay.zero,Pay.zero,0,0⟩

def triplePay (a : ℕ) := (score a 0).add ((score a 1).add (score a 2))

set_option maxHeartbeats 3000000 in
theorem initial_ok (lo : 4≤n) (hi : n≤6) (z : 1≤l) (b : l≤n) :
    ∃ t, Verified n 1 t ∧ weight (t.f.H n 1 0)=l ∧ t.fixed=(initial n l).preset ∧
      triplePay t.adaptive=(initial n l).adapt ∧
      (score t.adaptive 0).any=(initial n l).at0 ∧
      (score t.adaptive 1).any=(initial n l).atN ∧
      (score t.adaptive 2).any=(initial n l).atN := by
  interval_cases n <;> interval_cases l
  · exact ⟨_,v4_1_0_ok,by decide +kernel⟩
  · exact ⟨_,v4_1_1_ok,by decide +kernel⟩
  · exact ⟨_,v4_1_2_ok,by decide +kernel⟩
  · exact ⟨_,v4_1_3_ok,by decide +kernel⟩
  · exact ⟨_,v5_1_0_ok,by decide +kernel⟩
  · exact ⟨_,v5_1_1_ok,by decide +kernel⟩
  · exact ⟨_,v5_1_2_ok,by decide +kernel⟩
  · exact ⟨_,v5_1_3_ok,by decide +kernel⟩
  · exact ⟨_,v5_1_4_ok,by decide +kernel⟩
  · exact ⟨_,v6_1_0_ok,by decide +kernel⟩
  · exact ⟨_,v6_1_1_ok,by decide +kernel⟩
  · exact ⟨_,v6_1_2_ok,by decide +kernel⟩
  · exact ⟨_,v6_1_3_ok,by decide +kernel⟩
  · exact ⟨_,v6_1_4_ok,by decide +kernel⟩
  · exact ⟨_,v6_1_5_ok,by decide +kernel⟩

theorem code_wire (x : F) : code (wire x)=x.val := by
  have e : dig 1 x.val=wire x := by
    funext i
    rw [Subsingleton.elim i (0:Fin 1),dig,Fin.val_zero,tr_zero,ZMod.natCast_zmod_val];rfl
  change code (show W 1 from wire x)=_
  rw [← e,code_dig (by simpa using x.val_lt)]

end

end Ternary
#print axioms Ternary.initial_ok
#print axioms Ternary.code_wire
