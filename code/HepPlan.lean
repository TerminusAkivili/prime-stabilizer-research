import HepAlign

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

theorem Terminal.decode (k : Terminal s) : Decodable 2 Out s.group :=
  decodable (binary 7) (binary 3) s.sign.iso (terminal_iff.mp k)

theorem Ready.protocol (h : Ready s) :
    Run 2 Herald s.proj (fun f => mass (s.proj f)) :=
  (h.size.decode.finish h.wins).weaken (fun _ k => k.1)

def Builds (s : Code Reg) (k : ℕ) :=
  ∃ a : Score,Run 2 Herald s.proj a ∧
    (∀ x y,a (input x y)=gain k x y) ∧
    (Terminal s → bound k=M.scalar 0 ∨ Ready s ∧ valueKey s=k)

theorem Builds.reject (s : Code Reg) (e : bound i=M.scalar 0) : Builds s i :=
  ⟨_,.quit _,fun x y => by rw [gain,e,scalar_zero];rfl,fun _ => .inl e⟩

theorem Builds.leaf (h : Ready s) (k : valueKey s=i) : Builds s i :=
  ⟨_,h.protocol,fun x y => by rw [h.price,price,k],fun _ => .inr ⟨h,k⟩⟩

theorem Builds.join {k : ℕ} (h : Fork s t z) (e : (bound i).plus (bound j)=bound k)
    (f : Builds t i) (g : Builds z j) (b : Fintype.card t.group≤16) : Builds s k := by
  obtain ⟨x,a,c,_⟩ := f
  obtain ⟨y,r,d,_⟩ := g
  refine ⟨_,h.run a r,fun u v => ?_,fun l => ?_⟩
  · rw [Pi.add_apply,c,d,gain,gain,gain,← e,payout_add]
  have w := count_strict h.edge.lt
  rw [l] at w;exact (w.not_ge b).elim

theorem run_plan (p : Placed P l) (e : verify P i=true) (q : AtFrame π s l) : Builds s i := by
  induction p generalizing i π s with
  | skip => exact Builds.reject s (of_decide_eq_true e)
  | leaf j k m w =>
    simp only [verify,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
    obtain ⟨b,rfl⟩ := e
    obtain ⟨_,f⟩ := q.relay w
    obtain ⟨d,c⟩ := f.terminal (at_mem _ b)
    exact Builds.leaf d c
  | @fork j u v a b l p w _ _ ha hb =>
    simp only [verify,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.contains_iff_mem] at e
    obtain ⟨⟨⟨⟨⟨⟨z,k⟩,d⟩,rfl⟩,r⟩,a'⟩,b'⟩ := e
    obtain ⟨τ,c⟩ := q.relay w
    have g := Listed.index (at_mem _ z)
    have j' := g.shift τ
    obtain ⟨t,o,f,t₁,t₂⟩ := j'.fork (c.part g) k d
    refine Builds.join f r (ha a' (g.frame t₁)) (hb b' (g.frame t₂)) ?_
    obtain ⟨b,h⟩ := j'.present.real
    have m : Inside t b := by
      intro i hi
      obtain ⟨u,y,rfl⟩ := in_plain.mp ((t₁.mem _).mpr hi)
      exact h.signed (j'.at_mem y.1)
    exact (AbelPauli.count_le m.le).trans_eq (h.length.symm.trans j'.size)

end

end Heptad
#print axioms Heptad.Ready.protocol
#print axioms Heptad.run_plan
