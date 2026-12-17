import AncSplit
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

omit [AddCommGroup X] in
theorem sub_right (f g h : X → ℂ) : bracket f (g-h)=bracket f g-bracket f h := by
  simp [bracket,mul_sub,sum_sub_distrib]

omit [AddCommGroup X] in
theorem sub_left (f g h : X → ℂ) : bracket (g-h) f=bracket g f-bracket h f := by
  simp [bracket,sub_mul,sum_sub_distrib]

omit [AddCommGroup X] in
theorem twice (h : z*bracket f f=2) (g : X → ℂ) :
    mirror z f (mirror z f g)=g := by
  rw [mirror_apply,mirror_apply,sub_right,bracket_scale]
  have k : z*(bracket f g-z*bracket f g*bracket f f)= -(z*bracket f g) := by
    linear_combination -z*bracket f g*h
  rw [k,neg_smul];abel

omit [AddCommGroup X] in
theorem preserves (a : conj z=z) (h : z*bracket f f=2) : Preserves (mirror z f) := by
  intro u v
  rw [mirror_apply,mirror_apply,sub_left,sub_right,bracket_scale_left,sub_right,
    bracket_scale,bracket_scale,map_mul,a,bracket_symm]
  linear_combination z*bracket u f*bracket f v*h

omit [AddCommGroup X] in
theorem mirror_neg (z : ℂ) (v : X → ℂ) : mirror z (-v)=mirror z v := by
  simpa using mirror_scale z (-1) v

theorem conjugate (a : conj z=z) (h : z*bracket f f=2)
    (g₁ : Gate s (mirror z f)) (g₂ : Gate s (mirror z g)) :
    Gate s (mirror z (mirror z f g)) := by
  apply pull_mirror g₁ g₁ (preserves a h) (twice h)
  rw [twice h];exact g₂

def liftZ {I : Type} (w : I → ℤ) (i : I) := (w i:ℂ)

omit [AddCommGroup X] in
theorem z_inner (v u : X → ℤ) :
    bracket (liftZ v) (liftZ u)=((∑ i,v i*u i : ℤ):ℂ) := by
  simp [bracket,liftZ]

omit [AddCommGroup X] in
theorem z_mass (v : X → ℤ) : bracket (liftZ v) (liftZ v)=(energy v:ℂ) := by
  rw [z_inner];simp [energy,sq]

theorem children {a b v : X → ℤ} {q : ℕ} (n : 0<q)
    (h : energy v=2*q) (m : a-b=v) (u : energy a=2*q) (r : energy b=2*q)
    (l : Gate s (mirror (q:ℂ)⁻¹ (liftZ a))) (t : Gate s (mirror (q:ℂ)⁻¹ (liftZ b))) :
    Gate s (mirror (q:ℂ)⁻¹ (liftZ v)) := by
  have d := dot a b
  rw [m,u,r,h] at d
  have e : ∑ i,a i*b i=(q:ℤ) := by omega
  have nz : (q:ℂ)≠0 := by exact_mod_cast n.ne'
  have i : (q:ℂ)⁻¹*bracket (liftZ a) (liftZ a)=2 := by
    rw [z_mass,u];push_cast;field_simp
  have j : mirror (q:ℂ)⁻¹ (liftZ a) (liftZ b)= -liftZ v := by
    rw [mirror_apply,z_inner,e,Int.cast_natCast,inv_mul_cancel₀ nz,one_smul,← m]
    funext x;simp [liftZ]
  have w := conjugate (by simp) i l t
  rwa [j,mirror_neg] at w

end Ancilla

end
end Synthesis
#print axioms Synthesis.Ancilla.twice
#print axioms Synthesis.Ancilla.preserves
#print axioms Synthesis.Ancilla.children
