import HepHerald
import AbelUniqueness
import AbelWinning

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

def Terminal (s : Code Reg) := Fintype.card s.group=16

theorem terminal_iff : Terminal s ↔ Fintype.card s.group*Fintype.card Out=Fintype.card Reg := by
  rw [show Fintype.card Out=8 by simp [Out],show Fintype.card Reg=128 by simp [Reg]]
  unfold Terminal;omega

theorem useful_scale {z : ℂ} (n : z≠0) (h : Useful A) : Useful (z • A) := by
  obtain ⟨h,x,y,k⟩ := h
  obtain ⟨T,u⟩ := h.line
  refine ⟨from_line T (fun a b => ?_),x,y,smul_ne_zero n k⟩
  obtain ⟨c,e⟩ := u a b
  exact ⟨z*c,by rw [LinearMap.smul_apply,map_smul,e,smul_smul]⟩

theorem inherit_decoder {G : Op Reg Out} (h : ExactDecoder s A) (d : ExactDecoder s G)
    (p : Useful A) : Useful G := by
  obtain ⟨T,e⟩ := d.unique h
  obtain ⟨r,x,y,n⟩ := p
  obtain ⟨L,u⟩ := r.line
  refine ⟨from_line (T.trans L) ?_,x,y,fun z => n ?_⟩
  · intro a b
    change ∃ c : ℂ,L.map (T.map (G _))=_
    rw [e];exact u a b
  rw [← e,z,map_zero]

theorem accepted (h : Terminal s) (r : Live A) (e : s.supports A) (t : Useful A) :
    checks A=s.group := by
  exact (count_eq (s.forces e) (by rw [t.size r,h])).symm

def Ready (s : Code Reg) := ∃ A,ExactDecoder s A ∧ Useful A
theorem Ready.wins (h : Ready s) : Wins Useful s := by
  obtain ⟨A,d,k⟩ := h
  intro G l e t
  obtain ⟨z,n,f⟩ := Code.decoder l e t d.size
  have a := useful_scale (inv_ne_zero n) (inherit_decoder d f k)
  rwa [inv_smul_smul₀ n] at a

theorem Ready.of_record (l : Live A) (e : s.supports A) (t : checks A=s.group)
    (h : Useful A) : Ready s := by
  have a : Terminal s := by unfold Terminal;rw [← t,h.size l]
  obtain ⟨z,n,d⟩ := Code.decoder l e t (terminal_iff.mp a)
  exact ⟨_,d,useful_scale n h⟩

theorem Ready.start (h : Terminal s) (a : Safe A) (e : s.supports A) (t : Useful A) :
    Ready s := by
  have l : Live A := by
    obtain ⟨x,y,n⟩ := t.2
    exact ⟨a,fun z => n (by rw [z];rfl)⟩
  exact Ready.of_record l e (accepted h l e t) t

theorem Ready.size (h : Ready s) : Terminal s := by
  obtain ⟨_,d,_⟩ := h
  exact terminal_iff.mpr d.size

theorem Ready.correct (h : Ready s) :
    ∃ A : Op Reg Out,ExactDecoder s A ∧ SevenUniversal.universal (coeffs A) ∧
      ∃ x y,A (input x y)≠0 := by
  obtain ⟨A,d,w,x,y,n⟩ := h
  obtain ⟨T,q⟩ := w.direct
  exact ⟨_,d.turn T,q,x,y,T.ne n⟩

end

end Heptad
#print axioms Heptad.Ready.correct
#print axioms Heptad.Ready.start
#print axioms Heptad.Ready.wins
