import HepQuadratic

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

def clip (r : ℕ) : Out →+ Out where
  toFun x i := x i * bin 3 r i
  map_zero' := by ext;simp
  map_add' _ _ := by ext;simp [add_mul]

theorem clip_bin (r a : ℕ) : clip r (bin 3 a)=bin 3 (a &&& r) := by
  funext i
  change bin 3 a i*bin 3 r i=_
  rw [bin,bin,bin,SevenSites.bit_and,Nat.cast_mul]

def hsign (r : ℕ) (t : Out × Out) := χ (dot t.2 (clip r t.1))

theorem hsign_ray (r : ℕ) : Ray (hsign r) := by
  let L (x : Out × Out) : Out × Out →+ B := {
    toFun y := dot x.2 (clip r y.1)+dot y.2 (clip r x.1)
    map_zero' := by simp [dot]
    map_add' y z := by simp only [Prod.fst_add,Prod.snd_add,map_add,dot_add,dot_add'];abel }
  unfold hsign
  refine quad_ray χ (fun t : Out × Out => dot t.2 (clip r t.1)) L (fun x y => ?_)
  simp only [Prod.fst_add,Prod.snd_add,map_add,dot_add,dot_add',L,AddMonoidHom.coe_mk,
    ZeroHom.coe_mk];abel

def hmask (r : ℕ) (t : Out × Out) :=
  if clip r (t.2+t.1)=t.2+t.1 then (1:ℂ) else 0

theorem hmask_ray (r : ℕ) : Ray (hmask r) := by
  let f : Out × Out →+ Out := AddMonoidHom.snd _ _ + AddMonoidHom.fst _ _
  let e := (clip r).comp f - f
  simpa only [e,sub_eq_zero,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,f,
    AddMonoidHom.add_apply,hmask]
    using ray_fiber e 0 ⟨0,map_zero _⟩

def had (r : ℕ) := kernel (AbelPauli.diag (hsign r) (hmask r))

theorem had_safe (r : ℕ) : Safe (had r) := by
  refine safe_kernel ((safe_diag (hsign_ray r)).on_vec (hmask_ray r) ?_)
  intro t
  have h := congrFun t (0,0)
  simp [AbelPauli.diag,hsign,hmask,dot] at h

theorem xor8 (h : a<8) (k : b<8) : a ^^^ b<8 := Nat.xor_lt_two_pow (n:=3) h k

theorem hmask_num (r : ℕ) (e : a<8) (k : b<8) :
    hmask r (bin 3 b,bin 3 a) =
    if ((a ^^^ b) &&& r)=a ^^^ b then 1 else 0 := by
  have h := xor8 e k
  have z : ((a ^^^ b) &&& r)<8 := lt_of_le_of_lt Nat.and_le_left h
  change (if clip r (bin 3 a+bin 3 b)=bin 3 a+bin 3 b then _ else _)=_
  rw [← bin_xor,clip_bin]
  simp only [show bin 3 ((a ^^^ b) &&& r)=bin 3 (a ^^^ b) ↔ ((a ^^^ b) &&& r)=a ^^^ b
    from ⟨bin_inj z h,congrArg _⟩]

theorem hsign_num (r a : ℕ) (k : b<8) :
    hsign r (bin 3 b,bin 3 a)=I^(2*wt (a &&& b &&& r)) := by
  change χ (dot (bin 3 a) (clip r (bin 3 b)))=_
  rw [clip_bin,dot3 _ (lt_of_le_of_lt Nat.and_le_left k),chi_pow,Nat.and_assoc]

end

end Heptad
#print axioms Heptad.had_safe
#print axioms Heptad.hsign_num
#print axioms Heptad.hmask_num
