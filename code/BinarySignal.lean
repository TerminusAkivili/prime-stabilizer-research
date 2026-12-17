import BinarySquare
open Finset RankTransfer AbelPauli ComplexConjugate
open scoped Classical BigOperators
namespace Binary
noncomputable section
local notation "B" => ZMod 2
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod 2) ℂ)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z] {f g : X → ℂ}

def volume (f : X → ℂ) : ℂ := ∑ t : modes f,if t.val.1=0 then 1 else 0

theorem volume_ne (f : X → ℂ) : volume f≠0 := by
  have h : 0 < (∑ t : modes f,if t.val.1=0 then 1 else 0 : ℕ) := by
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,mem_univ _,?_⟩
    simp
  simpa [volume] using (Nat.cast_ne_zero (R:=ℂ)).mpr h.ne'

def signal (f : X → ℂ) (a b : X) : ℂ :=
  ∑ t : modes f,if t.val.1=a then t.val.2 b else 0

theorem off_left (f : X → ℂ) {a : X} (e : a∉moves f) (b : X) : signal f a b=0 :=
  sum_eq_zero fun t _ => if_neg fun k => e ⟨t.val,t.property,k⟩

theorem off_right (h : Ray f) {b : X} (e : b∉moves f) (a : X) : signal f a b=0 := by
  obtain ⟨c,v,k⟩ := separate _ e
  have j : ((0,c):Label X)∈modes f := by
    apply h.2
    intro t ht
    rw [skew_one]
    exact (k _ ⟨t,ht,rfl⟩).trans (AddChar.map_zero_eq_one t.2).symm
  apply Gauss.vanishes _ ⟨_,j⟩ (c b) v
  intro x
  simp [mul_ite,mul_comm]

theorem signal_at (h : Ray f) (t : modes f) {b : X} (e : b∈moves f) :
    signal f t.val.1 b=t.val.2 b*volume f := by
  obtain ⟨v,hv,rfl⟩ := e
  rw [signal,volume,mul_sum]
  symm
  apply Fintype.sum_equiv (Equiv.addRight t)
  intro w
  by_cases k : w.val.1=0
  · have m := (skew_one _ _).mp (commuting h.1 hv w.property)
    rw [k,AddChar.map_zero_eq_one] at m
    simp [k,m]
  simp [k]

end
end Binary
#print axioms Binary.volume_ne
#print axioms Binary.off_right
#print axioms Binary.signal_at
