import SynthStock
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

/-- A source register. For heralded use we stage a finite stock of
cubic resources before the live circuit. When the source itself is a
cubic state every request is filled directly, with certainty. -/
structure Bench (p : ℕ) [Fact p.Prime] where
  Θ : Type
  V : Type
  [group : AddCommGroup V]
  [size : Fintype V]
  elementary : Elementary p V
  state : Θ → V → ℂ
  unit : ∀ t,mass (state t)=1
  ready : Stock p state

attribute [instance] Bench.group Bench.size

def singleSite (X : Type) [AddCommGroup X] : (Fin 1 → X) ≃+ X where
  toFun f := f 0
  invFun x := fun _ => x
  left_inv f := funext fun i => congrArg f (Subsingleton.elim 0 i)
  right_inv _ := rfl
  map_add' _ _ := rfl

def cubes (p : ℕ) [Fact p.Prime] : Bench p where
  Θ := Unit
  V := Triple p
  elementary := triple p
  state := fun _ => cubicUnit p
  unit _ := unit_cubic p
  ready := by
    let T := Clifford.rename (singleSite (Triple p))
    have e : T.map (copies 1 (cubicUnit p))=cubicUnit p := by
      funext x;change (∏ _i : Fin 1,cubicUnit p x)=_
      simp
    refine ⟨1,Unit,inferInstance,fun _ => T.map.toLinearMap,
      fun _ => .turn _ _,fun _ _ => ⟨1,by rw [one_smul];exact e⟩,fun _ => ⟨(),?_⟩⟩
    change T.map (copies 1 (cubicUnit p))≠0
    rw [e];exact nz (unit_cubic p)

theorem cubic_mem (x : Triple p) : cubic x∈ringP p :=
  in_ring_p (char_root (field_site p) ZMod.stdAddChar _)

theorem cubic_defined (p : ℕ) [Fact p.Prime] : Over (K p) (cubicUnit p) := by
  refine ⟨_,inv_ne_zero (normal_ne (Triple p)),fun x => ?_⟩
  rw [Planar.cubicUnit,Pi.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ (normal_ne _)]
  exact sub_K (cubic_mem _)

theorem cubic_density (p : ℕ) [Fact p.Prime] : Dens (ringP p) (cubicUnit p) := by
  have v : normal (Triple p)*conj (normal (Triple p))∈ringP p := by
    rw [Complex.mul_conj,← Complex.sq_norm,
      eq_inv_of_mul_eq_one_left (normal_sq (Triple p)),Complex.ofReal_inv,Complex.ofReal_natCast]
    exact inverse_card (triple p)
  intro i j
  simp only [Planar.cubicUnit,Pi.smul_apply,smul_eq_mul,map_mul]
  rw [mul_mul_mul_comm];exact (ringP p).mul_mem v (Dens.of_mem cubic_mem _ _)

omit [Fintype X] [AddCommGroup X] in
theorem Over.power (e : Over L f) (n : ℕ) : Over L (copies n f) := by
  obtain ⟨u,v,k⟩ := e
  refine ⟨u^n,pow_ne_zero _ v,fun i => ?_⟩
  have t : ∏ j,u*f (i j) ∈ L := L.prod_mem fun j _ => k (i j)
  simpa [copies,prod_mul_distrib] using t

omit [Fintype X] [AddCommGroup X] in
theorem Dens.power (e : Dens R f) (n : ℕ) : Dens R (copies n f) := by
  intro i j;rw [copies,copies,map_prod,← prod_mul_distrib];exact R.prod_mem fun _ _ => e _ _

end
end Synthesis
#print axioms Synthesis.cubes
#print axioms Synthesis.cubic_defined
#print axioms Synthesis.cubic_density
