import HepDevice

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
open SevenSlices (Decoder GI rot atPhase phaseGate oct out)
open Complex (I)
variable {δ : Decoder}

theorem gauss_out (l : Labels) (δ : Decoder) (j a : ℕ) :
    gauss (out l δ j a)=∑ i∈range 8,
    multiplier δ a i*gauss (SevenSlices.column l δ.slice[i]! j) := by
  unfold out oct
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  generalize List.range 8=us
  induction us with
  | nil => exact gaussian_zero
  | cons i is ih =>
    simp only [List.foldr_cons,List.map_cons,List.sum_cons,beq_iff_eq,multiplier] at *
    split
    · rw [gaussian_add,gaussian_rot,ih]
    rw [zero_mul,zero_add,ih]

def instrument (s : Code Reg) (δ : Decoder) : Op Reg Out :=
  (16:ℂ) • ((device δ).comp s.proj)

theorem instrument_safe (h : lawful8 δ=true) (s : Code Reg) :
    Safe (instrument s δ) := ((device_safe h).comp s.leg.safe).scale _

theorem instrument_supported (s : Code Reg) (δ : Decoder) :
    s.supports (instrument s δ) := by
  intro f;rw [instrument,LinearMap.smul_apply,LinearMap.comp_apply,s.fix];rfl

theorem Fits.decode (h : Fits s l) (p : Terminal s) (e : SevenSlices.coordinates l δ=true)
    (j : ℕ) (ha : a<8) :
    coeffs (instrument s δ) a j=gauss (out l δ j a) := by
  rw [coeffs,instrument,LinearMap.smul_apply,LinearMap.comp_apply,Pi.smul_apply,smul_eq_mul,
    device_num e _ ha,gauss_out,mul_sum]
  exact sum_congr rfl fun i _ => by rw [h.column p,mul_left_comm]

def Shape (A : Op Reg Out) :=
  A (D 0)=0 ∧ A (D 3)=0 ∧ A (D 4)=0 ∧ A (D 7)=0 ∧
    A (D 5)= -A (D 1) ∧ A (D 6)= -A (D 2)

theorem Fits.shape (p : Fits s l) (h : Terminal s)
    (e : ∀ w<128,SevenSlices.shape l w=true) (δ : Decoder) : Shape (instrument s δ) := by
  have g (w) (k : w<128) := e w k
  simp only [SevenSlices.shape,List.all_cons,List.all_nil,Bool.and_eq_true,and_true,
    beq_iff_eq] at g
  have z (j : ℕ) (q : ∀ w<128,SevenSlices.column l w j=(0,0)) : s.proj (D j)=0 := by
    funext i
    obtain ⟨w,k,rfl⟩ := Heptad.onto i
    have r := p.column h w j
    rw [q w k,gaussian_zero] at r
    exact (mul_eq_zero.mp r.symm).resolve_left (by norm_num)
  have t (j : ℕ) (q : ∀ w<128,SevenSlices.column l w (j+4)=rot 2 (SevenSlices.column l w j)) :
      s.proj (D (j+4))= -s.proj (D j) := by
    funext i
    obtain ⟨w,k,rfl⟩ := Heptad.onto i
    have r := p.column h w (j+4)
    rw [q w k,gaussian_rot,p.column h,Complex.I_sq,neg_one_mul,← mul_neg] at r
    exact (mul_left_cancel₀ (by norm_num : (16:ℂ)≠0) r.symm)
  have n0 := z 0 (fun w k => (g w k).1.1)
  have n3 := z 3 (fun w k => (g w k).1.2.1)
  have n4 := z 4 (fun w k => (g w k).1.2.2.1)
  have n7 := z 7 (fun w k => (g w k).1.2.2.2)
  have n5 : s.proj (D 5)= -s.proj (D 1) := t 1 (fun w k => (g w k).2.1)
  have n6 : s.proj (D 6)= -s.proj (D 2) := t 2 (fun w k => (g w k).2.2)
  simp [Shape,instrument,n0,n3,n4,n7,n5,n6]

end

end Heptad
#print axioms Heptad.Fits.decode
#print axioms Heptad.Fits.shape
