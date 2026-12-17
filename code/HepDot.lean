import HepBinary

namespace Heptad
open Finset RankTransfer ComplexConjugate AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open SevenBits (bit wt pm)
open SevenFlags (Labels phase)
open scoped Classical BigOperators
noncomputable section
variable {n i j a b c d r u v w : ℕ}
variable {x y : ℂ} {ψ : Inp} {f g : Reg → ℂ} {s t : Code Reg}
   {A : Op Reg Out} {l m : Labels}

def count (x : Space n) := ∑ i,(x i).val
def dot (x y : Space n) := ∑ i,x i*y i
abbrev χ : Dual B := ZMod.stdAddChar

theorem count7 (w : ℕ) : count (bin 7 w)=wt w := by
  simp only [count,bin_val,Fin.sum_univ_eq_sum_range]
  rw [SevenSites.weight,SevenSites.digits]
  simp only [sum_range_succ,sum_range_zero,zero_add,List.sum_cons,List.sum_nil,add_zero]
  abel

theorem count3 (h : w<8) : count (bin 3 w)=wt w := by
  rw [← count7]
  simp only [count,bin_val,Fin.sum_univ_eq_sum_range,sum_range_succ]
  rw [bit_out (n:=3) h (show 3≤3 by decide),bit_out (n:=3) h (show 3≤4 by decide),
    bit_out (n:=3) h (show 3≤5 by decide),bit_out (n:=3) h (show 3≤6 by decide)]
  simp

theorem dot_bin (n a b : ℕ) : dot (bin n a) (bin n b)=(count (bin n (a &&& b)):B) := by
  simp [dot,count,SevenSites.bit_and,bin]

theorem dot7 (a b : ℕ) : dot (bin 7 a) (bin 7 b)=(wt (a &&& b):B) := by rw [dot_bin,count7]

theorem dot3 (a : ℕ) (h : b<8) : dot (bin 3 a) (bin 3 b)=(wt (a &&& b):B) := by
  rw [dot_bin,count3 (lt_of_le_of_lt Nat.and_le_right h)]

theorem flip (x y : Space n) : dot x y=dot y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_add (x y z : Space n) : dot (x+y) z=dot x z+dot y z := by
  simp [dot,add_mul,sum_add_distrib]
theorem dot_add' (x y z : Space n) : dot x (y+z)=dot x y+dot x z := by
  simp [dot,mul_add,sum_add_distrib]

theorem chi_nat (k : ℕ) : χ (k:B)=(pm k:ℂ) := by
  rw [← ZMod.natCast_mod k 2]
  rcases Nat.mod_two_eq_zero_or_one k with e|e
  · simp [pm,e]
  simp [pm,e,χ,bit_sign]

theorem chi_pow (k : ℕ) : χ (k:B)=Complex.I^(2*k) := by
  rw [pow_mul,Complex.I_sq,show (k:B)=k • (1:B) by simp,AddChar.map_nsmul_eq_pow]
  rw [show χ 1= -1 from bit_sign]

def freq (n : ℕ) : Space n →+ Dual (Space n) where
  toFun z := {
    toFun x := χ (dot z x)
    map_zero_eq_one' := by simp [dot]
    map_add_eq_mul' x y := by rw [dot_add',AddChar.map_add_eq_mul] }
  map_zero' := by ext x : 1;simp [dot]
  map_add' x y := by ext t : 1;exact (congrArg χ (dot_add _ _ _)).trans (χ.map_add_eq_mul _ _)

theorem freq_bij (n : ℕ) : Function.Bijective (freq n) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,AddChar.card_eq.symm⟩
  intro x y h;funext i
  let d : Space n := fun j => if j=i then 1 else 0
  simpa [dot,d,mul_ite] using (ZMod.injective_stdAddChar
    (show χ (dot x d)=χ (dot y d) from DFunLike.congr_fun h _))

def axes (n : ℕ) : Space n × Space n ≃+ Label (Space n) :=
  (AddEquiv.refl _).prodCongr (AddEquiv.ofBijective _ (freq_bij n))

def tag (n w : ℕ) := axes n (bin n (w%2^n),bin n (w/2^n%2^n))

theorem tags (n : ℕ) (u : Label (Space n)) :
    ∃ w,w<2^n*2^n ∧ tag n w=u := by
  obtain ⟨⟨x,y⟩,rfl⟩ := (axes n).surjective u
  refine ⟨num x+2^n*num y,?_,?_⟩
  · have h := Nat.mul_le_mul_left (2^n) (show num y+1≤2^n from num_lt y)
    rw [Nat.mul_succ] at h
    have t := num_lt x
    omega
  rw [tag,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (num_lt x),
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (num_lt x),zero_add,
    Nat.mod_eq_of_lt (num_lt y),bin_num,bin_num]

end

end Heptad
#print axioms Heptad.freq_bij
#print axioms Heptad.tags
#print axioms Heptad.dot7
