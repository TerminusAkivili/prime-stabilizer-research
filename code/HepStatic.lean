import HepSyndromes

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
variable {o z r' : Code Reg} {K H : AddSubgroup (Label Reg)} {Y : Type} [Fintype Y]
   {V : Y → Code Reg} {p : Label Reg}

open SevenFlags (neg atom tokens key full levels parents kernels sumM potential fixedForm)
open SevenFlagData (groups table)
open SevenPaths (part)
open SevenGame (M factor m3)
open SevenAchieve (bound)
variable {G : Labels}

variable {cost : Score} {q : ℕ → Score}

open SevenFlags (mask)

theorem sum_payout (l : List M) (x y : ℂ) :
    payout (sumM l) x y=(l.map fun a => payout a x y).sum := by
  induction l with
  | nil => exact scalar_zero x y
  | cons a l ih =>
    change payout (a.plus (sumM l)) x y=_
    rw [payout_add,ih,List.map_cons,List.sum_cons]

theorem syndrome_sum {T : Fin 16 → Code Reg} (g : Index G)
    (p : ∀ i,Fits (T i) (answer G i)) (x y : ℂ) :
    ∑ i,price (T i) x y=payout (fixedForm table (tokens G)) x y := by
  let f (i : ℕ) := gain (key (tokens G) full (full ^^^ mask i)) x y
  have h (i : Fin 16) : price (T i) x y=f i := by rw [price,answer_key g (p i)]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range f,fixedForm,sum_payout,kernels,List.map_map,
    List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  rfl

theorem Useful.ready (h : Useful A) (e : Live A) :
    ∃ s : Code Reg,s.group=checks A ∧ Ready s := by
  obtain ⟨l,_,_,_,m⟩ := e.effect
  let s : Code Reg := ⟨checks A,l⟩
  have k : s.supports A := by
    intro f
    change A (l.proj 0 f)=_
    rw [Lift.on_vec,map_smul,map_sum]
    simp only [map_smul,m,inv_smul_smul₀ (l.phase_ne _ _),sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ]
    exact inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero) _
  exact ⟨s,rfl,Ready.of_record e k rfl h⟩

theorem fixed_bound (r : Static 2 Herald cost) (h : Normal x y) :
    cost (input x y)≤m3 x y/3 := by
  obtain ⟨b,q,e⟩ := r.trim erases
  rw [e _ (identical_input x y)]
  rcases q.sectors unlocked with rfl|⟨K,_,_,⟨A,a,d,rfl⟩,w⟩
  · exact div_nonneg (m3_nn h) (by norm_num)
  obtain ⟨s,m,p⟩ := d.ready a
  obtain ⟨l,c,π,k⟩ := p.charted
  have g := c.index.shift π
  obtain ⟨T,j,f⟩ := g.resolve k
  rw [m] at f
  apply le_trans (w f _ (fun i => price (T i) x y) (fun _ => gain_nn _ _ _) (by
    rintro i G ⟨z,d,k,y⟩ _
    exact le_of_eq ((Ready.of_record z d k y).price _ _)))
  rw [syndrome_sum g j,c.index.tokens]
  have b := c.check
  simp only [SevenFlags.checkRow,Bool.and_eq_true] at b
  apply le_trans (payout_mono b.1.2 x y)
  rw [scalar_payout h];norm_num;exact le_of_eq (by ring)

end

end Heptad
#print axioms Heptad.syndrome_sum
#print axioms Heptad.Useful.ready
#print axioms Heptad.fixed_bound
