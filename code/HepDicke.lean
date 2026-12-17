import HepObservable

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

open SevenMatrix (entry impulse)
open SevenFlags (weight)

def D (i : ℕ) (x : Reg) : ℂ := if count x=i then 1 else 0
@[simp] theorem D_at (i w : ℕ) : D i (bin 7 w)=(if wt w=i then 1 else 0) := by
  rw [D,count7]

theorem impulse_term (a w i j : ℕ) :
    conj (D i (bin 7 w+bin 7 (sh a)))*obs a (D j) (bin 7 w+bin 7 (sh a)) =
      if wt w=j then impulse a w i else 0 := by
  rw [← bin_xor,obs_src,D_at,D_at]
  simp only [impulse,SevenAction.fourth,SevenAction.power,sh]
  split_ifs <;> simp

theorem entry_term (a i j : ℕ) :
    ((weight j).map fun w => impulse a w i).sum=bracket (D i) (obs a (D j)) := by
  have e := Equiv.sum_comp (Equiv.addRight (bin 7 (sh a))) (fun x => conj (D i x)*obs a (D j) x)
  have h : (weight j).Nodup := List.nodup_range.filter _
  rw [bracket,← e,wire_sum,← List.sum_toFinset _ h]
  simp only [Equiv.coe_addRight,impulse_term,← sum_filter]
  congr 1
  ext w
  simp [weight]

theorem entries (l : Labels) (i j : ℕ) :
    entry l i j=bracket (D i) ((l.map fun a => obs a (D j)).sum) := by
  induction l with
  | nil => simp [entry,bracket]
  | cons a l ih =>
    change ((weight j).map (fun w => impulse a w i)).sum+entry l i j=_
    rw [entry_term,ih,List.map_cons,List.sum_cons]
    simp [bracket,mul_add,sum_add_distrib]

theorem Fits.entries (h : Fits s l) (i j : ℕ) :
    entry l i j=Fintype.card s.group*bracket (D i) (s.proj (D j)) := by
  rw [Heptad.entries,h.average,bracket_scale]

theorem Fits.observed (h : Fits s l) (b i j : ℕ) (u : ∀ a ∈ l,SevenSieve.comm a b=true) :
    entry (l.map (SevenSieve.mul · b)) i j=
      (Fintype.card s.group:ℂ)*bracket (D i) (s.proj (obs b (D j))) := by
  rw [Heptad.entries,← bracket_scale,← h.average,List.map_map]
  exact congrArg (fun f => bracket (D i) (List.sum f)) (List.map_congr_left fun a ha =>
    obs_mul (u a ha) _)

end

end Heptad
#print axioms Heptad.Fits.entries
#print axioms Heptad.Fits.observed
