import SynthKnown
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
variable {c : X → ℂ} {t : Y → ℂ} {a₀ : Y} {all : Bool}

open FieldReturn
open Weyl (Register)

omit [Fintype Y] [AddCommGroup Y] in
theorem pivot_ne (h : t a₀=1) : t≠0 := fun v => one_ne_zero (h.symm.trans (congrFun v _))

theorem FieldModel.post (h : FieldModel s L) (e : Elementary p X) (d : Elementary p Y)
    (n : c≠0) (u : t a₀=1) : Produce s c t false ↔ Returns L c t := by
  obtain ⟨θ,b⟩ := h.test
  exact ⟨fun q => q.returns θ e h.inclusion b,Sufficient.succeed h.sufficient e d n (pivot_ne u)⟩

theorem FieldModel.fixed (h : FieldModel s L) (e : Elementary p X) (d : Elementary p Y)
    (n : c≠0) (u : t a₀=1) :
    Produce s c t false ↔ ∀ a,t a∈multipliers (coordinates L c) :=
  (h.post e d n u).trans (fixed_catalyst L c t a₀ u)

theorem FieldModel.none (h : FieldModel s L) (d : Elementary p Y) (u : t a₀=1) :
    Produce s (fun _ : Unit => 1) t false ↔ ∀ a,t a∈L := by
  have e : Elementary p Unit := fun x => Subsingleton.elim _ _
  have n : (fun _ : Unit => (1:ℂ))≠0 := fun v => one_ne_zero (congrFun v ())
  rw [h.post e d n u,no_catalyst L t a₀ u]
  exact forall_congr' fun i => ⟨fun ⟨x,a⟩ => a ▸ x.property,fun a => ⟨⟨_,a⟩,rfl⟩⟩

def DegreeAtMost (L : Subfield ℂ) {Y : Type} (t : Y → ℂ) (m : ℕ) :=
  let E := IntermediateField.adjoin L (Set.range t)
  Module.Finite L E ∧ finrank L E≤m

theorem FieldModel.degree (h : FieldModel s L) (d : Elementary p Y) (u : t a₀=1)
    (n : ℕ) :
    (∃ c : Register p n → ℂ,c≠0 ∧ Produce s c t false) ↔ DegreeAtMost L t (p^n) := by
  constructor
  · rintro ⟨c,v,k⟩
    have l := degree_bound L c v t _ u ((h.post (reg p n) d v u).mp k)
    simpa only [reg_size] using l
  intro g
  obtain ⟨c,v,k⟩ := (selectable_catalyst L t _ u (p^n)).mpr g
  let q := Fintype.equivFinOfCardEq (reg_size p n)
  have n : c ∘ q ≠ 0 := by
    intro a;apply v;funext i
    obtain ⟨j,rfl⟩ := q.surjective i
    exact congrFun a j
  refine ⟨c ∘ q,n,(h.fixed (reg _ _) d n u).mpr ?_⟩
  have x : coordinates L (c ∘ q) = coordinates L c := by
    unfold coordinates;rw [Set.range_comp,q.range_eq_univ,Set.image_univ]
  change ∀ a,Stable (coordinates L (c ∘ q)) (t a)
  rw [x];exact (fixed_catalyst L c _ _ u).mp k

def Choose (s : Bench p) (t : Y → ℂ) (all : Bool) :=
  ∃ (n : ℕ) (c : Register p n → ℂ),c≠0 ∧ Produce s c t all

theorem FieldModel.algebraic (h : FieldModel s L) (d : Elementary p Y) (u : t a₀=1) :
    Choose s t false ↔ ∀ a,IsAlgebraic L (t a) := by
  let E := IntermediateField.adjoin L (Set.range t)
  constructor
  · rintro ⟨n,r⟩ a
    have g := (h.degree d u n).mp r
    letI : Module.Finite L E := g.1
    let x : E := ⟨_,IntermediateField.subset_adjoin _ _ (Set.mem_range_self a)⟩
    obtain ⟨q,b,w⟩ := IsIntegral.of_finite L x
    apply IsIntegral.isAlgebraic
    refine ⟨q,b,?_⟩
    change Polynomial.aeval (E.val x) q=0
    change Polynomial.aeval x q=0 at w
    rw [Polynomial.aeval_algHom_apply,w,map_zero]
  intro b
  have r : Module.Finite L E := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨i,rfl⟩;exact (b i).isIntegral)
  obtain ⟨n,g⟩ := pow_unbounded_of_one_lt (finrank L E) (Fact.out:p.Prime).one_lt
  exact ⟨n,(h.degree d u n).mpr ⟨r,g.le⟩⟩

set_option synthInstance.maxHeartbeats 120000 in
theorem algebraic_base (p : ℕ) [Fact p.Prime] (z : ℂ) :
    IsAlgebraic (K p) z ↔ IsAlgebraic ℚ z := by
  have tower : IsScalarTower ℚ (K p) ℂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  rw [isAlgebraic_iff_isIntegral,isAlgebraic_iff_isIntegral]
  exact ⟨@isIntegral_trans ℚ (K p) ℂ _ _ _ _ _ _ tower _ z,
    @IsIntegral.tower_top ℚ (K p) ℂ _ _ _ _ _ _ tower z⟩

theorem FieldModel.algebraic_Q (h : FieldModel s (K p)) (d : Elementary p Y) (u : t a₀=1) :
    Choose s t false ↔ ∀ a,IsAlgebraic ℚ (t a) :=
  (h.algebraic d u).trans (forall_congr' fun i => algebraic_base p (t i))

end
end Synthesis
#print axioms Synthesis.FieldModel.fixed
#print axioms Synthesis.FieldModel.none
#print axioms Synthesis.FieldModel.degree
#print axioms Synthesis.FieldModel.algebraic_Q
