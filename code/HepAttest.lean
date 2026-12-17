import HepDecode
import HepComplete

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

theorem Shape.eval (h : Shape A) (x y : ℂ) (k : Out) :
    A (input x y) k=SevenLinear.F x y*(x*A (D 1) k+y*A (D 2) k) := by
  obtain ⟨e,r,q,w,k₁,k₂⟩ := h
  rw [expand,SevenLinear.column,SevenLinear.F]
  simp only [e,r,q,w,k₁,k₂,Pi.zero_apply,Pi.neg_apply];ring

theorem Shape.useful (h : Shape A)
    (v : ∀ j∈[1,2],∀ y<8,coeffs A y j=ccz (bin 3 y)*coeffs A 0 j)
    (w : coeffs A 0 1≠0 ∨ coeffs A 0 2≠0) : Useful A := by
  refine ⟨from_line (Clifford.rename (AddEquiv.refl Out)) ?_,?_⟩
  · intro x y
    refine ⟨A (input x y) (bin 3 0),?_⟩
    change A (input x y)=_
    funext t
    obtain ⟨a,e,rfl⟩ := onto t
    unfold coeffs at v
    rw [Pi.smul_apply,smul_eq_mul,h.eval,h.eval,v 1 (by simp) a e,v 2 (by simp) a e]
    ring
  by_contra! k
  have g (n : ℂ) (e : SevenLinear.F 1 n≠0) : coeffs A 0 1+n*coeffs A 0 2=0 := by
    have r := h.eval 1 n (bin 3 0)
    rw [k,Pi.zero_apply,one_mul] at r
    exact (mul_eq_zero.mp r.symm).resolve_left e
  have f := g 2 (by norm_num [SevenLinear.F])
  have d := g 3 (by norm_num [SevenLinear.F])
  rcases w with z|z
  · apply z;linear_combination 3*f-2*d
  apply z;linear_combination d-f

theorem out_sign (h : a<8) :
    I^(if a=7 then 2 else 0 : ℕ)=ccz (bin 3 a) := by
  have z : ∀ i : Fin 8,SevenBits.cczSign i.val=(if i.val=7 then -1 else 1) := by decide
  rw [ccz_at,z ⟨a,h⟩]
  simp only
  split <;> norm_num [Complex.I_sq]

theorem Listed.ready (h : Listed l) (p : Fits s l) : Ready s := by
  obtain ⟨δ,e,k⟩ := h.hardware
  have r : Terminal s := p.length.symm.trans h.index.size
  simp only [SevenSlices.decodesAll,SevenSlices.toCCZ,Bool.and_eq_true,Bool.or_eq_true,
    bne_iff_ne,SevenSlices.words,List.all_eq_true,List.mem_range,oct,beq_iff_eq] at e
  obtain ⟨⟨⟨⟨⟨a,b⟩,_⟩,g⟩,u⟩,v⟩ := e
  refine Ready.start r (instrument_safe k s) (instrument_supported s δ)
    ((p.shape r b δ).useful ?_ ?_)
  · intro j hj y hy
    rw [p.decode r a _ hy,p.decode r a _ (by decide)]
    rw [List.mem_cons,List.mem_singleton] at hj
    rcases hj with rfl|rfl
    · rw [u _ hy,gaussian_rot,out_sign hy]
    rw [v _ hy,gaussian_rot,out_sign hy]
  rw [p.decode r a _ (by decide),p.decode r a _ (by decide)]
  exact g.imp gaussian_ne gaussian_ne

theorem charted_iff : Ready s ↔ Charted s := by
  refine ⟨Ready.charted,?_⟩
  rintro ⟨l,h,π,p⟩
  obtain ⟨t,q⟩ := h.index.present.real
  exact (q.moved p).ready (h.ready q)

end

end Heptad
#print axioms Heptad.Shape.useful
#print axioms Heptad.Listed.ready
#print axioms Heptad.charted_iff
