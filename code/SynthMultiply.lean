import SynthInject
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

def frequencies (p : ℕ) [Fact p.Prime] : ZMod p →+ Dual (ZMod p) where
  toFun k := {
    toFun x := ZMod.stdAddChar (k*x)
    map_zero_eq_one' := by simp
    map_add_eq_mul' x y := by rw [mul_add,AddChar.map_add_eq_mul] }
  map_zero' := by apply DFunLike.ext;intro x;simp
  map_add' a b := by
    apply DFunLike.ext;intro x
    change ZMod.stdAddChar ((a+b)*x)=ZMod.stdAddChar (a*x)*ZMod.stdAddChar (b*x)
    rw [add_mul,AddChar.map_add_eq_mul]

def frequency (p : ℕ) [Fact p.Prime] : ZMod p ≃+ Dual (ZMod p) :=
  AddEquiv.ofBijective (frequencies p) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨by
      intro x y e
      have h : ZMod.stdAddChar (x*1)=ZMod.stdAddChar (y*1) :=
        DFunLike.congr_fun e 1
      simpa using ZMod.injective_stdAddChar h,AddChar.card_eq.symm⟩)

def fourier (p : ℕ) [Fact p.Prime] : Clifford (ZMod p) (ZMod p) :=
  (Clifford.fourier (ZMod p)).trans (Clifford.rename (frequency p).symm)

theorem fourier_point (x k : ZMod p) : (fourier p).map.toLinearMap (point x) k =
    normal (ZMod p)*ZMod.stdAddChar (k*x) := by
  change normal (ZMod p)*(∑ y,frequency p k y*point x y)=_
  simp [point,mul_ite];exact Or.inl rfl

def tof (t : Triple p) : Triple p := (t.1+t.2.1*t.2.2,t.2)

theorem diagonal_tof (x a b : ZMod p) :
    diag cubic (pair ((fourier p).map.toLinearMap (point x)) (point (a,b))) =
    pair ((fourier p).map.toLinearMap (point (x+a*b))) (point (a,b)) := by
  funext ⟨k,w⟩
  change cubic (k,w)*(_*point (a,b) w)=_*point (a,b) w
  by_cases e : w=(a,b)
  · subst w
    simp only [cubic,fourier_point,mul_add,AddChar.map_add_eq_mul,mul_assoc];ring
  · simp [point,e]

theorem multiply (s : Bench p) : Move s (tof (p:=p)) := by
  let T := fourier p
  let W := ZMod p × ZMod p
  refine Move.of_gate ((((turn s T).side W).seq (cubic_gate s)).seq
    ((turn s T.symm).side W)) (fun ⟨x,a,b⟩ => ?_)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,extend_point,diagonal_tof,extend_pair]
  change pair (T.map.symm (T.map (point (x+a*b)))) (point (a,b))=_
  rw [T.map.symm_apply_apply,← point_pair];rfl

end
end Synthesis
#print axioms Synthesis.fourier_point
#print axioms Synthesis.multiply
