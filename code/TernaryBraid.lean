import TernaryCharacter

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

open StrangePhase
open StrangePlan (E)

theorem braid_len {a b c : List E} (x : a.length=d) (y : b.length=d) (z : c.length=d) :
    (braid a b c).length=3*d := by
  induction d generalizing a b c with
  | zero => simp [List.length_eq_zero_iff.mp x,braid]
  | succ d ih =>
    cases a <;> cases b <;> cases c <;> simp only [List.length_cons,List.length_nil] at x y z
      <;> try omega
    simp only [braid,List.length_cons]
    rw [ih (by omega) (by omega) (by omega)]
    omega

theorem fft_len (n : ℕ) (a : List ℕ) (x : ℕ) : (fft n a x).length=3^a.length := by
  induction a generalizing x with
  | nil => simp [fft]
  | cons k a ih => rw [fft,List.length_cons,pow_succ']; exact braid_len (ih _) (ih _) (ih _)

theorem lookup_braid {a b c : List E} {j : ℕ}
    (x : j<a.length) (y : j<b.length) (z : j<c.length) (t : F) :
    lookup (braid a b c) (t.val+3*j) = turn (lookup a j) (lookup b j) (lookup c j) t.val := by
  induction j generalizing a b c with
  | zero =>
    cases a <;> cases b <;> cases c <;> simp only [List.length_cons,List.length_nil] at * <;> try omega
    rcases casesF t with rfl|rfl|rfl <;> rfl
  | succ j ih =>
    cases a <;> cases b <;> cases c <;> simp only [List.length_cons,List.length_nil] at * <;> try omega
    rw [show t.val+3*(j+1)=t.val+3*j+3 by omega,braid]
    exact ih (by omega) (by omega) (by omega)

def pre {M : Type} (a : M) (x : Fin r → M) := Fin.cons (α:=fun _ => M) a x
theorem code_pre (a : F) (s : W r) : code (pre a s)=a.val+3*code s := by
  have z := below (m:=1) a.val_lt (code_lt s)
  rw [Nat.add_comm 1] at z
  apply dig_inj (code_lt _) z
  rw [dig_code]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [pre,Fin.cons_zero,dig,Fin.val_zero,tr_zero,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,
      zero_mul,add_zero,ZMod.natCast_zmod_val]
  · rw [pre,Fin.cons_succ,dig,Fin.val_succ,tr_succ,pow_one,Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt a.val_lt,zero_add]
    exact (congrFun (dig_code s) j).symm

theorem pre_onto (v : W (r+1)) : ∃ a s, v=pre a s := by
  obtain ⟨⟨a,s⟩,e⟩ := (Fin.consEquiv (fun _ : Fin (r+1) => F)).surjective v
  exact ⟨_,_,e.symm⟩

theorem wave_rec (k : Fin r → V n) (h : V n) (s : W r) (t : F) (v : V n) :
    wave (pre h k) (pre t s) v =
    ∑ u : F, ch (u*t) * wave k s (v+u • h) := by
  rw [wave,← (Fin.consEquiv (fun _ : Fin (r+1) => F)).sum_comp]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  rw [wave,mul_sum]
  apply sum_congr rfl
  intro x _
  have p : dot (pre u x) (pre t s)=u*t+dot x s := by
    simp [dot,pre,Fin.sum_univ_succ]
  have g : lin (pre h k) (pre u x) = u • h+ lin k x := by
    simp [pre,lin_apply,Fin.sum_univ_succ]
  change ch (dot (pre u x) _) * (mark (v+lin (pre h k) (pre u x)) : ℂ) = _
  rw [p,g,ch_add,mul_assoc,add_assoc]

theorem wave_turn (k : Fin r → V n) (h : V n) (s : W r) (t : F) (v : V n)
    (a b c : E) (x : embed a=wave k s v) (y : embed b=wave k s (v+h))
    (z : embed c=wave k s (v+2 • h)) :
    embed (turn a b c t.val)=wave (pre h k) (pre t s) v := by
  have p : StrangePhase.ω^(2*t.val)=ch (2*t) := by
    rw [← ch_nat,Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_ofNat]
  rw [wave_rec,sum3,turn,embed_add,embed_add,embed_phase,embed_phase,
    p,← ch_nat,ZMod.natCast_zmod_val,x,y,z]
  simp [two_smul,two_mul]

end

end Ternary
#print axioms Ternary.wave_turn
#print axioms Ternary.lookup_braid
