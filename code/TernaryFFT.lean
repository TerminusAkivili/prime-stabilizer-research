import TernaryBraid

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

open StrangePhase

@[simp] theorem unpack_zero (n : ℕ) : unpackV n 0 =0 := by
  ext i <;> simp [unpackV,slot,raw]

theorem rows_pre (n r x : ℕ) (a : List ℕ) :
    rows n (r+1) (x::a) = pre (unpackV n x) (rows n r a) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [rows,pre,atN]
  · simp [rows,pre,atN]

theorem fft_eq {a : List ℕ} {v b : ℕ} (e : a.length=r) (u : Clean a)
    (s : W r) (h : fits b v) (size : b+4*r<64) :
    embed (lookup (fft n a v) (code s)) = wave (rows n r a) s (unpackV n v) := by
  induction r generalizing a v b with
  | zero =>
    have t : s=0 := Subsingleton.elim _ _
    rw [List.length_eq_zero_iff.mp e,t,code_zero,fft,mark_eq]
    simp [lookup,embed,wave,dot,lin_apply]
  | succ r ih =>
    cases a with
    | nil => simp at e
    | cons k a =>
      have len : a.length=r := by simpa using e
      obtain ⟨t,z,rfl⟩ := pre_onto s
      have hv := u k (by simp)
      have c : Clean a := fun w hw => u w (by simp [hw])
      have j (w : ℕ) : code z < (fft n a w).length := by rw [fft_len,len];exact code_lt z
      rw [code_pre,fft,lookup_braid (j _) (j _) (j _),rows_pre]
      refine wave_turn _ _ _ _ _ _ _ _ (ih len c z h (by omega)) ?_ ?_
      · rw [ih len c z (h.add hv (by omega)) (by omega),unpack_add h hv (by omega)]
      · rw [ih len c z (h.add hv.twice (by omega)) (by omega),
          unpack_add h hv.twice (by omega),unpack_twice hv]

structure Raw (k : Fin r → V n) (s : W r) (x z : V n)
    (m a b c d : ℤ) : Prop where
  mass : wave k s 0 = (m:ℂ)
  nn : 0≤m
  clock : power k s z=(a:ℝ)
  shift : power k s x=(b:ℝ)
  diag : power k s (x+z)=(c:ℝ)
  anti : power k s (x+2 • z)=(d:ℝ)

theorem read_leaf {v : Node} (b : FitsFrame n r 2 v.f)
    (s : W r) (h : leafOK n v (code s)=true) :
    ∃ m a c d e : ℤ, Raw (v.f.H n r) s (v.f.L n 2 0) (v.f.L n 2 1) m a c d e ∧
      kind m a c d e<4 ∧ give (3*m.toNat) (kind m a c d e)=score v.adaptive (code s) := by
  have bd := b.bound
  have ch := b.size.2.2.1
  let w := fun x => lookup (fft n v.f.k x) (code s)
  have t {x j : ℕ} (u : fits j x) (hj : j≤6) :
      embed (w x)=wave (v.f.H n r) s (unpackV n x) := fft_eq b.size.1 ch s u (by omega)
  have u {x j : ℕ} (h : fits j x) (hj : j≤6) :
      power (v.f.H n r) s (unpackV n x)=↑(StrangePlan.sq (w x)) := by
    rw [embed_sq,t h hj,power]
  have a : fits 2 (atN v.f.u 0) := b.size.2.2.2 _ (atN_mem (by rw [b.size.2.1];decide))
  have z : fits 2 (atN v.f.u 1) := b.size.2.2.2 _ (atN_mem (by rw [b.size.2.1];decide))
  simp only [leafOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩ := h
  refine ⟨_,_,_,_,_,⟨?_,h1,u z (by decide),u a (by decide),?_,?_⟩,h2,pay_eq h3⟩
  · have f := t (x:=0) (j:=0) (by intro i;simp [raw]) (by decide)
    rw [unpack_zero,embed,show (w 0).2=0 from eq_of_beq h0] at f
    simpa using f.symm
  · exact (by simpa only [unpack_add a z (by decide)] using u (a.add z (by decide)) (by decide))
  · exact (by simpa only [unpack_add a z.twice (by decide),unpack_twice z]
                using u (a.add z.twice (by decide)) (by decide))

end

end Ternary
#print axioms Ternary.fft_eq
#print axioms Ternary.read_leaf
