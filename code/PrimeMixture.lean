import PrimeSend
import FidelityCompose
open Finset RankTransfer RegisterPath Postselect AbelPauli
open scoped Classical
namespace PrimeCircuit
noncomputable section
variable {p n m : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module (ZMod p) X] [Module (ZMod p) Y] [Module (ZMod p) Z]

open Fidelity
variable {J I : Type} [Fintype I] [Fintype J]

/-- First draw a classical value with probability |w a|². Then use
a fixed stabilizer schedule. Both the value and its entire transcript
are retained. The equality is on the full input Hilbert space. -/
def Mixture (p : ℕ) {X Y J : Type} [Fintype X] [Fintype Y] [AddCommGroup X]
    [AddCommGroup Y] (K : J → Kernel X Y) : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (e : J ≃ A × B)
    (w : A → ℂ) (T : A → B → Op X Y), mass w=1 ∧
    (∀ a, Schedule p (T a)) ∧ ∀ j, kernel (K j) = w (e j).1 • T (e j).1 (e j).2

section
omit [Module (ZMod p) X] [Module (ZMod p) Y] [Module (ZMod p) Z] [Fact p.Prime]

variable {K : J → Kernel X Y} {M : I → Kernel Y Z}

theorem Mixture.pure (h : Schedule p (fun j => kernel (K j))) :
    Mixture p K := by
  let e : J ≃ Unit × J := ⟨fun j => ((),j),Prod.snd,fun _ => rfl,fun _ => rfl⟩
  exact ⟨Unit,J,inferInstance,inferInstance,e,fun _ => 1,fun _ j => kernel (K j),
    by simp [mass],fun _ => h,fun j => (one_smul ℂ _).symm⟩

theorem Mixture.random [Nonempty I] {L : I → J → Kernel X Y}
    (h : ∀ i, Schedule p (fun j => kernel (L i j))) : Mixture p (Fidelity.choice L) := by
  refine ⟨I,J,inferInstance,inferInstance,Equiv.refl _,fun _ => normal I,
    fun i j => kernel (L i j),by simpa [mass,mul_comm] using normal_sq I,h,?_⟩
  intro t
  exact LinearMap.ext fun f => act_choice L t f

omit [Fintype J] [Fintype I] in
theorem independent_mass (a : J → ℂ) (b : I → ℂ) [Fintype J] [Fintype I] :
    mass (fun t : J × I => a t.1 * b t.2) = mass a * mass b := by
  simp only [mass,Fintype.sum_prod_type,norm_mul,mul_pow,Finset.sum_mul,Finset.mul_sum]
  exact sum_comm

omit [Fintype J] [Fintype I] in
theorem Mixture.seq (h : Mixture p K) (g : Mixture p M) :
    Mixture p (cascade K M) := by
  obtain ⟨A,B,_,_,e,w,T,hw,ht,eq⟩ := h
  obtain ⟨C,D,_,_,d,v,U,hv,hu,ed⟩ := g
  let l : J × I ≃ (A × C) × B × D := {
    toFun t := (((e t.1).1,(d t.2).1),(e t.1).2,(d t.2).2)
    invFun t := (e.symm (t.1.1,t.2.1),d.symm (t.1.2,t.2.2))
    left_inv t := by simp
    right_inv t := by simp }
  refine ⟨A × C,B × D,inferInstance,inferInstance,l,fun t => w t.1*v t.2,
    fun t j => (U t.2 j.2).comp (T t.1 j.1),
    by rw [independent_mass,hw,hv,mul_one],fun t => (ht _).seq (hu _),?_⟩
  intro j
  apply LinearMap.ext
  intro f
  refine (act_cascade K M j f).trans ?_
  change kernel (M j.2) (kernel (K j.1) f) = _
  rw [eq,ed]
  simp only [LinearMap.smul_apply,LinearMap.comp_apply,map_smul,l,
    Equiv.coe_fn_mk,smul_smul]
end

end
end PrimeCircuit
#print axioms PrimeCircuit.Mixture.seq
