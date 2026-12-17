import AncLayout
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
    [AddCommGroup Z] [Fintype Z] {f g : X → ℂ} {A : Op X Y} {B : Op Y Z}
    {u : Label X}
open Postselect (Triple cubic)
open RegisterPath (normal normal_sq normal_ne)
open Planar (cubicUnit unit_cubic)
variable {s : Bench p} {I J : Type} [Fintype I] [Fintype J]
    {F : s.Θ → I → Op X Y} {G : s.Θ → J → Op Y Z}
namespace Ancilla
local notation "𝔽" => ZMod p
local notation "χ" => ZMod.stdAddChar

omit [Fact p.Prime] [Fintype X] in
theorem dual (h : Elementary p X) : Elementary p (Dual X) := by
  intro l
  apply DFunLike.ext;intro x
  rw [AddChar.nsmul_apply,char_root h];rfl

theorem match_signs (e : Elementary p X) (a : ∀ i,g i=f i ∨ g i= -f i)
    (t : Gate s (mirror z g)) : Gate s (mirror z f) := by
  let P (x : X) := g x≠f x
  let w (x) : ℂ := if P x then -1 else 1
  have v : Gate s (diag w) := by
    apply (sign s e P).on_points
    intro i;funext x
    simp [AbelPauli.diag,w,P]
  have u : diag w f=g := by
    funext i
    change w i*f i=g i
    by_cases h : P i
    · rw [show w i= -1 from if_pos h,neg_one_mul];exact ((a i).resolve_left h).symm
    rw [show w i=1 from if_neg h,one_mul];exact (not_ne_iff.mp h).symm
  have k : Preserves (diag w) := diag_gram (by intro x;unfold w;split <;> simp)
  apply pull_mirror v v k
  · intro x;funext i
    change w i*(w i*x i)=x i
    unfold w;split <;> simp
  rwa [u]

theorem flat (s : Bench p) (e : Elementary p X) (S : Finset X)
    (m : S.card=2*p^n) (t : ∀ x∈S,f x=1 ∨ f x= -1) (b : ∀ x∉S,f x=0) :
    Gate s (mirror ((p:ℂ)^n)⁻¹ f) := by
  let Y := Weyl.Register p n
  have a := reg p n
  have k : Fintype.card S=Fintype.card (Dual Y ⊕ Dual Y) := by
    rw [Fintype.card_coe,m,Fintype.card_sum,AddChar.card_eq,reg_size,two_mul]
  let d := Fintype.equivOfCardEq k
  obtain ⟨i,g,l,h⟩ := layout S d p
  let v := wave Y (low p X) (high p X)
  have w : v=push i (v ∘ i) := pushed_eq i.injective (fun _ => rfl) h
  have u := both (field_site p) (both (field_site p) e)
  have r := two_rows s a u (low p X) (high p X)
  rw [reg_size,Nat.cast_pow,show wave Y (low p X) (high p X)=v from rfl,w] at r
  refine match_signs e ?_ (embedded i.injective e (both (dual a) u) r)
  intro x
  change v (i x)=_ ∨ v (i x)=_
  by_cases q : x∈S
  · rcases t x q with z|z <;> rw [z] <;> first | exact g x q | exact (by simpa using (g x q).symm)
  · exact .inl ((l x q).trans (b x q).symm)

end Ancilla

end
end Synthesis
#print axioms Synthesis.Ancilla.match_signs
#print axioms Synthesis.Ancilla.flat
