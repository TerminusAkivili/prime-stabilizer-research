import AbelChannel
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

theorem Safe.extendOp {A : Op X Y} (h : Safe A) :
    Safe (extendOp (Z:=Z) A) := by
  intro W _ _ F hf hn
  let G := fun t : X × Z × W => F ((t.1,t.2.1),t.2.2)
  have e : Ray G := hf.rename AddEquiv.prodAssoc.symm
  have ne : along A G≠0 := by
    intro z
    apply hn
    exact funext fun t => congrFun z (t.1.1,t.1.2,t.2)
  exact (h _ _ e ne).rename AddEquiv.prodAssoc

omit [AddCommGroup X] [AddCommGroup Y] in
theorem bracket_pair (f g : X → ℂ) (a b : Y → ℂ) :
    bracket (pair f a) (pair g b) = bracket f g * bracket a b := by
  simp only [bracket,pair,Fintype.sum_prod_type,sum_mul_sum,map_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

namespace Channel
variable {J : Type} [Fintype J] {V : J → Type} [∀ j,Fintype (V j)] [∀ j,AddCommGroup (V j)]

def withSide (A : Channel X J V) (Z : Type) [AddCommGroup Z] [Fintype Z] :
    Channel (X × Z) J (fun j => V j × Z) where
  run j := extendOp (A.run j)
  program := .spectator A.program
  total := A.total.spectator
  safe j := (A.safe j).extendOp

def turn (T : Clifford X Y) : Channel X Unit (fun _ => Y) where
  run _ := T.map.toLinearMap
  program := .unitary T
  total f g := by rw [Fintype.sum_unique];exact T.gram f g
  safe _ := T.safe

def prep (X : Type) [AddCommGroup X] [Fintype X] {v : Y → ℂ} (h : Ray v)
    (k : mass v=1) : Channel X Unit (fun _ => X × Y) where
  run _ := attach v
  program := .ancilla v h k
  total f g := by
    rw [Fintype.sum_unique]
    exact (bracket_pair f g v v).trans (by rw [bracket_self,k,Complex.ofReal_one,mul_one])
  safe _ W _ _ F hf _ := by
    let e : (X × Y) × W ≃+ (X × W) × Y :=
      (AddEquiv.prodAssoc.trans ((AddEquiv.refl X).prodCongr AddEquiv.prodComm)).trans
        AddEquiv.prodAssoc.symm
    exact (hf.tensor h).rename e

def read (X Y : Type) [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y] :
    Channel (X × Y) X (fun _ => Y) where
  run x := rows x
  program := .read
  total f g := (Fintype.sum_prod_type (fun t => conj (f t)*g t)).symm
  safe x W _ _ F hf hn := by
    have e := hf.rename (AddEquiv.prodAssoc (M:=X) (N:=Y) (P:=W)).symm
    have k := e.cut (ray_point x)
    rw [cut_point] at k
    exact k hn

def coin (X : Type) [AddCommGroup X] [Fintype X] (s : J → ℂ) (h : mass s=1) :
    Channel X J (fun _ => X) where
  run j := s j • (LinearMap.id : Op X X)
  program := .random s h
  total f g := by
    simp only [LinearMap.smul_apply,LinearMap.id_apply,bracket_scale_left,bracket_scale,
      ← mul_assoc,← sum_mul]
    simp_rw [mul_comm (s _) (conj (s _))]
    change bracket s s * _ = _
    rw [bracket_self,h,Complex.ofReal_one,one_mul]
  safe j := Safe.scale (A:=LinearMap.id) (fun _ _ _ _ h _ => h) _

def split {I : Type} [Fintype I] [AddCommGroup I] (s : X →+ I) (z : I → X)
    (hz : ∀ i, s (z i)=i) : Channel X I (fun _ => s.ker) where
  run i := pull s.ker.subtype (z i)
  program := .split s z hz
  total f g := by
    let e : I × s.ker ≃ X := {
      toFun t := z t.1 + t.2.val
      invFun x := (s x,⟨x-z (s x),by rw [AddMonoidHom.mem_ker,map_sub,hz,sub_self]⟩)
      left_inv t := by
        have k : s t.2.val=0 := t.2.property
        apply Prod.ext
        · simp [hz,k]
        apply Subtype.ext
        simp [hz,k]
      right_inv x := by simp }
    exact (Fintype.sum_prod_type (fun t => conj (f (e t))*g (e t))).symm.trans
      (Equiv.sum_comp e (fun x => conj (f x)*g x))
  safe _ := pull_safe _ _

end Channel

end
end AbelPauli
#print axioms AbelPauli.Channel.split
#print axioms AbelPauli.Channel.read
#print axioms AbelPauli.Channel.prep
