import HepPresent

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

abbrev Perm := Equiv.Perm (Fin 7)
variable {π τ : Perm}

def shuffle (π : Perm) : Reg ≃+ Reg where
  toFun x i := x (π.symm i)
  invFun x i := x (π i)
  left_inv x := funext fun _ => congrArg x (π.symm_apply_apply _)
  right_inv x := funext fun _ => congrArg x (π.apply_symm_apply _)
  map_add' _ _ := rfl

def gate (π : Perm) := Clifford.rename (shuffle π)
@[simp] theorem shuffle_at (π : Perm) (x : Reg) (i : Fin 7) : shuffle π x (π i)=x i :=
  congrArg _ (π.symm_apply_apply i)

theorem gate_apply (π : Perm) (f : Reg → ℂ) (x : Reg) : (gate π).map f x=f (shuffle π.symm x) := rfl

@[simp] theorem gate_copies (π : Perm) (ψ : Inp) : (gate π).map (copies 7 ψ)=copies 7 ψ := by
  funext x
  exact Equiv.prod_comp π (fun i => ψ (x i))

@[simp] theorem gate_input (π : Perm) (x y : ℂ) : (gate π).map (input x y)=input x y :=
  gate_copies _ _

theorem gate_inv (π : Perm) (f : Reg → ℂ) : (gate π.symm).map ((gate π).map f)=f :=
  (gate π).map.symm_apply_apply f

def pin (π : Perm) (w : ℕ) := num (shuffle π (bin 7 w))
def place (π : Perm) (g : ℕ) :=
  pin π (sh g)+128*pin π (SevenFlags.clock g)+16384*(g/16384)

theorem pin_lt (π : Perm) (w : ℕ) : pin π w<128 := num_lt _
@[simp] theorem bin_pin (π : Perm) (w : ℕ) : bin 7 (pin π w)=shuffle π (bin 7 w) := bin_num _

theorem place_fields (π : Perm) (a : ℕ) :
    sh (place π a)=pin π (sh a) ∧ SevenFlags.clock (place π a)=pin π (SevenFlags.clock a) ∧
      place π a/16384=a/16384 := by
  have := pin_lt π (sh a)
  have := pin_lt π (SevenFlags.clock a)
  unfold place sh SevenFlags.shift SevenFlags.clock at *
  omega

theorem place_lt (π : Perm) (h : a<32768) : place π a<32768 := by
  have t := (place_fields π a).2.2;omega

theorem pin_wt (π : Perm) (a : ℕ) : wt (pin π a)=wt a := by
  rw [← count7,bin_pin,← count7 a]
  exact Equiv.sum_comp π.symm (fun i => (bin 7 a i).val)

theorem pin_and (π : Perm) (a b : ℕ) :
    wt (pin π a &&& pin π b)=wt (a &&& b) := by
  rw [← bit_weight,← bit_weight a b]
  have e := Equiv.sum_comp π.symm (fun i => (bin 7 a i).val*(bin 7 b i).val)
  change (∑ i : Fin 7,(shuffle π (bin 7 a) i).val*(shuffle π (bin 7 b) i).val)=_ at e
  simpa only [← bin_pin,bin_val] using e

theorem place_phase (π : Perm) (a : ℕ) : phase (place π a)=phase a := by
  obtain ⟨e,b,c⟩ := place_fields π a
  simp only [phase,e,b,c,pin_and,sh]

theorem place_lab (π : Perm) (a : ℕ) : lab (place π a)=(gate π).lab (lab a) := by
  obtain ⟨e,b,_⟩ := place_fields π a
  apply Prod.ext
  · change bin 7 (sh _)=shuffle π (bin 7 (sh a))
    rw [e,bin_pin]
  ext x : 1
  change χ (dot (bin 7 (SevenFlags.clock (place π a))) x)=
    χ (dot (bin 7 (SevenFlags.clock a)) (shuffle π.symm x))
  rw [b,bin_pin]
  apply congrArg χ
  rw [dot,← Equiv.sum_comp π]
  exact sum_congr rfl fun i _ => by rw [shuffle_at];rfl

theorem place_inj (π : Perm) (h : a<32768) (e : b<32768) (z : place π a=place π b) : a=b := by
  apply code_inj h e
  · apply (gate π).lab.injective
    rw [← place_lab,← place_lab,z]
  rw [phaseI,phaseI,← place_phase π a,← place_phase π b,z]

end

end Heptad
#print axioms Heptad.place_phase
#print axioms Heptad.place_lab
#print axioms Heptad.place_inj
