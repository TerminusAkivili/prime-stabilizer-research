import AbelSpectra
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
variable {A : Op X Y} {B : Op Y Z} {u a : Label X} {v b : Label Y} {w : Label Z}

def Clifford.idGate (X : Type) [AddCommGroup X] [Fintype X] : Clifford X X :=
  ⟨LinearEquiv.refl _ _,AddEquiv.refl _,fun _ _ => rfl,
    fun _ => ⟨1,one_ne_zero,fun _ => (one_smul _ _).symm⟩⟩

def Clifford.pulse (u : Label X) : Clifford X X :=
  ⟨unitaryEquiv (op u) (shift_bracket u) rfl,AddEquiv.refl _,shift_bracket u,
    fun w => ⟨skew w u,dne _ _,fun f => swap w u f⟩⟩

theorem Clifford.skew_map (T : Clifford X Y) (u a : Label X) :
    skew (T.lab u) (T.lab a)=skew u a := by
  have t (x) : links T.map.toLinearMap x (T.lab x) := link_iff.mpr (T.act x)
  exact ((t u).skew (t a) (by
    intro h
    exact (T.ne (ray_point 0).1) (show T.map.toLinearMap (point 0)=0 by rw [h];rfl))).symm

def Orbit (f : X → ℂ) (g : Y → ℂ) :=
  ∃ (T : Clifford X Y) (c : ℂ),c≠0 ∧ g=c • T.map f

namespace Orbit
variable {g : Y → ℂ} {h : Z → ℂ}

theorem gate (T : Clifford X Y) (f : X → ℂ) : Orbit f (T.map f) :=
  ⟨T,1,one_ne_zero,(one_smul _ _).symm⟩

theorem scale (f : X → ℂ) {c : ℂ} (nc : c≠0) : Orbit f (c • f) :=
  ⟨.idGate _,c,nc,rfl⟩

theorem refl (f : X → ℂ) : Orbit f f := gate (.idGate _) f

theorem trans (e : Orbit f g) (d : Orbit g h) : Orbit f h := by
  obtain ⟨T,c,hc,rfl⟩ := e
  obtain ⟨L,a,ha,rfl⟩ := d
  exact ⟨T.trans L,a*c,mul_ne_zero ha hc,by rw [map_smul,smul_smul];rfl⟩

theorem symm (e : Orbit f g) : Orbit g f := by
  obtain ⟨T,c,hc,rfl⟩ := e
  refine ⟨T.symm,c⁻¹,inv_ne_zero hc,?_⟩
  rw [map_smul,inv_smul_smul₀ hc];exact (T.map.symm_apply_apply f).symm

theorem ne (e : Orbit f g) (n : f≠0) : g≠0 := by
  obtain ⟨T,c,hc,rfl⟩ := e
  exact smul_ne_zero hc (T.ne n)

theorem ray (e : Orbit f g) (n : Ray f) : Ray g := by
  obtain ⟨T,c,hc,rfl⟩ := e
  exact (T.ray n).scale hc
end Orbit

theorem Live.output {s : Code X} (l : Live A) (m : s.supports A)
    (e : checks A=s.group) (q : links A u v) (f : X → ℂ) :
    visibility (A f) v = ‖bracket f (shift u (s.proj f))‖^2 / mass (s.proj f)^2 := by
  obtain ⟨d,hd,t⟩ := s.ratio m l e
  obtain ⟨a,_,h⟩ := link_iff.mp q
  have hu := q.in_source l
  rw [e] at hu
  have z := eigen_unit (matrix_ne l.ne) ((link_eigen _ _ _ _).mpr h)
  have b : s.proj (shift u f)=shift u (s.proj f) := s.sign.commutes 0 _ hu
  rw [visibility,energy,coeff,h,bracket_scale,t,b,s.factor d t,norm_mul,mul_pow,z,one_mul,
    norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero _ hd.ne')]

end
end AbelPauli
#print axioms AbelPauli.Live.output
#print axioms AbelPauli.Orbit.trans
