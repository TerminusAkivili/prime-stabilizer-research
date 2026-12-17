import TernaryParity
import AbelMirror
import TernaryCorrections

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

open AbelPauli RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {k h : Fin r → V n} {s t : W r} {v x z : V n} {f g : W n → ℂ}
    {K : AddSubgroup (Label (W n))}

variable {y y' : Q → ℂ} {m : ℤ} {A : Op (W n) Q} {a : Good k} {p : L}

open StrangePhase
open StrangeCubic (Three T U Flat Same)
variable {u u' : T}

theorem perm_two {M : Type} {a b c d : M} (h : List.Perm [a,b] [c,d]) :
    (c=a ∧ d=b) ∨ (c=b ∧ d=a) := by
  have e : c∈[a,b] := h.mem_iff.mpr (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl
  · exact .inl ⟨rfl,by simpa using h.cons_inv.symm⟩
  exact .inr ⟨rfl,by simpa using ((List.Perm.swap a c []).trans h).cons_inv.symm⟩

theorem perm_three {M : Type} (a v : Three M)
    (h : List.Perm [a.x,a.y,a.z] [v.x,v.y,v.z]) : Same a v := by
  rcases a with ⟨a,b,c⟩
  rcases v with ⟨x,y,z⟩
  change List.Perm [a,b,c] [x,y,z] at h
  have e : x∈[a,b,c] := h.mem_iff.mpr (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with e|e|e
  · subst x
    rcases perm_two h.cons_inv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl rfl
    exact .inr (.inr (.inr (.inl rfl)))
  · subst x
    rcases perm_two ((List.Perm.swap a b _).trans h).cons_inv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inr (.inr (.inr (.inr (.inr rfl))))
    exact .inr (.inl rfl)
  subst x
  rcases perm_two ((List.Perm.swap a c _).trans
    ((List.Perm.cons a (.swap b c [])).trans h)).cons_inv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inr (.inr (.inl rfl))
  exact .inr (.inr (.inr (.inr (.inl rfl))))

theorem common_frame (a : Flat u) (b : Flat u')
    (h : (P (ket u)).Perm (P (ket u'))) : Same (StrangeCubic.spec u) (StrangeCubic.spec u') := by
  have e := h.map (fun x => 9*x)
  change List.Perm (List.map _ [profile (ket u) dz,(tripleP (ket u)).x,
    (tripleP (ket u)).y,(tripleP (ket u)).z]) (List.map _ [profile (ket u') dz,
    (tripleP (ket u')).x,(tripleP (ket u')).y,(tripleP (ket u')).z]) at e
  simp only [ket_clock a,ket_clock b,tripleP_eq a,tripleP_eq b,List.map_cons,List.map_nil,
    mul_div_cancel₀ _ (by norm_num : (9:ℝ)≠0)] at e
  exact perm_three _ _ e.cons_inv

theorem bar_ket (u : T) : bar (ket u)=ket (StrangeClassify.flip u) := ket_ext rfl rfl rfl

theorem classification (a : equatorial y) (b : equatorial y') (h : (P y).Perm (P y')) :
    Orbit y y' ∨ Orbit (bar y) y' := by
  obtain ⟨u,hu,p⟩ := a.flatFrame
  obtain ⟨v,hv,q⟩ := b.flatFrame
  have t := common_frame hu hv ((perm_P p).symm.trans (h.trans (perm_P q)))
  rcases classify_flat hu hv t with e|e
  · exact .inl (p.trans (e.trans q.symm))
  rw [← bar_ket] at e
  exact .inr (p.conjugate.trans (e.trans q.symm))

end

end Ternary
#print axioms Ternary.classification
