import HepTwo
import SevenPairAll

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
variable {π τ : Perm}
open SevenSieve (comm span extend mul xspan signs cores sixCore)
open SevenSection (unsigned)
open SevenFlags (clock)
open SevenColumns (cases7 matrices row transform)

abbrev Base (s : Code Reg) := Contains s sixCore

theorem rotate : ∃ π,pin π 126=63 := by
  refine ⟨Equiv.swap 0 6,bin_inj (n:=7) (pin_lt _ _) (by decide) ?_⟩
  rw [bin_pin]
  change (fun i : Fin 7 => bin 7 126 ((Equiv.swap (0:Fin 7) 6).symm i))=bin 7 63
  apply funext
  decide +kernel

theorem rotate_six (h : Contains s [16510,32512]) :
    ∃ π,∃ t,Moved π s t ∧ Base t := by
  obtain ⟨π,e⟩ := rotate
  obtain ⟨t,k⟩ := moved π s
  have x := (k (SevenOdd.negWord 1 126)).mp (h _ (by decide))
  have z := (k (SevenOdd.negWord 128 126)).mp (h _ (by decide))
  rw [(place_axis π (by decide : 126<128)).1,e] at x
  rw [(place_axis π (by decide : 126<128)).2.1,e] at z
  refine ⟨π,t,k,?_⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl|g
  · exact x
  rw [List.mem_singleton] at g;subst a;exact z

def digit (a i : ℕ) := bit (sh a) i + 2 * bit (clock a) i

theorem digit_lt (a i : ℕ) : digit a i<4 := by unfold digit bit;omega

theorem digit_sum (a b i : ℕ) : digit (a ^^^ b) i=digit a i ^^^ digit b i := by
  have h : ∀ x y z w : Fin 2,
      (x.val+z.val)%2+2*((y.val+w.val)%2)=
      (x.val+2*y.val) ^^^ (z.val+2*w.val) := by decide +kernel
  rw [digit,← (sh_mod (a ^^^ b)).1,← (sh_mod (a ^^^ b)).2,sh,(SevenProduct.axes _ _).1,
    (SevenProduct.axes _ _).2,SevenProduct.bit_xor,SevenProduct.bit_xor]
  exact h ⟨_,bit_bound _ _⟩ ⟨_,bit_bound _ _⟩ ⟨_,bit_bound _ _⟩ ⟨_,bit_bound _ _⟩

def Member (s : Code Reg) (a : ℕ) := a<16384 ∧ lab a∈s.group
def Starts (s : Code Reg) (a : ℕ) := Member s a ∧ digit a 0=0
def Pair (s : Code Reg) (a b : ℕ) :=
  Starts s a ∧ Starts s b ∧ a≠0 ∧ b≠0 ∧ a≠b

theorem Member.add (a₁ : Member s a) (b₁ : Member s b) : Member s (a ^^^ b) :=
  ⟨xor14 a₁.1 b₁.1,by rw [lab_add];exact s.group.add_mem a₁.2 b₁.2⟩

theorem Starts.add (a₁ : Starts s a) (b₁ : Starts s b) : Starts s (a ^^^ b) :=
  ⟨a₁.1.add b₁.1,by rw [digit_sum,a₁.2,b₁.2,Nat.xor_zero]⟩

def face := [0,63,8064,8127]

theorem six_face : unsigned (span sixCore)=face := by decide +kernel

theorem Base.face_mem (h : Base s) (e : a∈face) : Member s a := by
  rw [← six_face] at e
  exact ⟨unsigned_lt e,h.span.unsigned_mem e⟩

theorem Base.clear (h : Base s) (k : Member s a) :
    ∃ i∈face,Starts s (a ^^^ i) := by
  have t : ∀ x : Fin 4,∃ i∈face,digit i 0=x.val := by decide +kernel
  obtain ⟨i,r,q⟩ := t ⟨_,digit_lt a 0⟩
  exact ⟨i,r,k.add (h.face_mem r),by rw [digit_sum,q];exact Nat.xor_self _⟩

theorem xor_flip (e : a ^^^ b=c) : a=c ^^^ b := by
  rw [← e,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem Base.pair (h : Base s) (t : Terminal s) : ∃ a b,Pair s a b := by
  obtain ⟨x,w,k,e⟩ := more t (l:=face) (by decide)
  obtain ⟨i,r,u⟩ := h.clear (a:=x) ⟨w,k⟩
  let a := x ^^^ i
  obtain ⟨y,d,n,f⟩ := more t (l:=face++face.map (a ^^^ ·))
    (by rw [List.length_append,List.length_map];decide)
  obtain ⟨j,z,v⟩ := h.clear (a:=y) ⟨d,n⟩
  refine ⟨a,_,u,v,fun q => e ?_,fun q => f (List.mem_append_left _ ?_),
    fun q => f (List.mem_append_right _ (List.mem_map.mpr ⟨j,z,(xor_flip q.symm).symm⟩))⟩
  · simpa [xor_flip (show x ^^^ i=0 from q)] using r
  simpa [xor_flip q] using z

end

end Heptad
#print axioms Heptad.rotate_six
#print axioms Heptad.digit_sum
#print axioms Heptad.Base.pair
