import HepPlan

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
open SevenAchieve (verify verifyAll listAt at_mem Plan)
open SevenPaths (aligns Placed word)
open SevenFirst (letters Counts target types available signed top)
variable {P : Plan} {b₀ : Counts}
open SevenFlags (fixedKeys mask)
variable {ps : List Plan}
def answerList (G : Labels) := kernels.map fun k => part G full (full ^^^ k)

theorem paired_plans (v : verifyAll ps l=true) :
    List.Forall₂ (fun p k => verify p k=true) ps l := by
  induction ps generalizing l with
  | nil =>
    cases l
    · exact .nil
    contradiction
  | cons p ps ih =>
    cases l with
    | nil => contradiction
    | cons i l =>
      rw [verifyAll,Bool.and_eq_true] at v
      exact .cons v.1 (ih v.2)

theorem plan_at (v : verifyAll ps (fixedKeys G)=true)
    (p : List.Forall₂ Placed ps (answerList G)) (i : Fin 16) :
    ∃ P,Placed P (answer G i) ∧ verify P (key (tokens G) full (full ^^^ mask i))=true := by
  have a := paired_plans v
  have z : i.val<(answerList G).length := by simp [answerList,kernels]
  have j := z.trans_eq p.length_eq.symm
  have w := p.get j z
  have q := a.get j (j.trans_eq a.length_eq)
  simp only [answerList,fixedKeys,kernels,List.get_eq_getElem,List.getElem_map,
    List.getElem_range] at w q
  exact ⟨_,w,q⟩

theorem terminal_plan (g : Index G) {i : Fin 16} (p : Fits s (answer (G.map (place π)) i))
    (h : Terminal s) (v : verifyAll ps (fixedKeys G)=true)
    (e : List.Forall₂ Placed ps (answerList G)) (x y : ℂ) :
    price s x y=0 ∨ Ready s ∧ price s x y=mass (s.proj (input x y)) := by
  obtain ⟨P,q,r⟩ := plan_at v e i
  obtain ⟨_,_,_,k⟩ := run_plan q r (g.frame p)
  rcases k h with d|⟨b,_⟩
  · left
    rw [price,answer_key (g.shift π) p,g.tokens,gain,d,scalar_zero]
  exact .inr ⟨b,(b.price _ _).symm⟩

theorem fixed_witness (c : Listed G) (p : Fits s (G.map (place π))) (h : K≤s.group)
    (v : verifyAll ps (fixedKeys G)=true)
    (e : List.Forall₂ Placed ps (answerList G))
    (m : sumM ((fixedKeys G).map bound)=M.scalar 32) :
    ∃ a,Static 2 (Based K Herald) a ∧
    ∀ x y,Normal x y → a (input x y)=m3 x y/3 := by
  have g := c.index.shift π
  have t : Terminal s := p.length.symm.trans g.size
  obtain ⟨V,b,w⟩ := g.resolve p
  obtain ⟨a,j,r⟩ := t.decode.fixed w (Based K Herald)
  refine ⟨_,j,fun x y n => le_antisymm
    (fixed_bound (j.weaken fun _ k => k.2) n) ?_⟩
  have z : fixedForm table (tokens G)=M.scalar 32 := by
    simpa only [fixedKeys,List.map_map,Function.comp_def,bound,fixedForm] using m
  have f := r (input x y) (fun i => price (V i) x y) (by
    intro i
    have d : Terminal (V i) := by rw [Terminal,w.group];exact t
    rcases terminal_plan c.index (b i) d v e x y with q|⟨k,q⟩
    · exact .inl q
    refine .inr ⟨?_,q⟩
    intro A l u i'
    exact ⟨by rw [i',w.group];exact h,(k.wins A l u i').1⟩)
  rw [syndrome_sum g b,c.index.tokens,z,scalar_payout n] at f
  norm_num at f;linarith

end

end Heptad
#print axioms Heptad.plan_at
#print axioms Heptad.terminal_plan
#print axioms Heptad.fixed_witness
