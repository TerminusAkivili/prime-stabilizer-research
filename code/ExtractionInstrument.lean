/- A single finite instrument for all nonstabilizer inputs of each size.
   First draw a plan uniformly. Its normalized path uses the prescribed
   number of copies. Accept the left summand of its output and discard
   the right one. The completeness identity quantifies over arbitrary
   joint input vectors. -/
import RegisterLinear
open Finset Postselect RankTransfer ComplexConjugate PauliLine PrimeFourier
namespace RegisterPath
noncomputable section
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
variable {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
abbrev count (p : ℕ) := 2*p^2*(p-2)
abbrev Inputs (p : ℕ) (V : Type) := Fin (count p) → V

theorem has_plan (p : ℕ) [Fact p.Prime] (V : Type) [Zero V] : Nonempty (Plan p V) :=
  ⟨Sum.inl (0,0),0,⟨fun _ => 1,fun _ => one_ne_zero⟩,fun _ _ => 0⟩

structure Machine (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V] where
  reject : Plan p V → Type
  [size : ∀ s, Fintype (reject s)]
  run : ∀ s, (Inputs p V → ℂ) →ₗ[ℂ] (Triple p ⊕ reject s → ℂ)
  iso : ∀ s x y, bracket (run s x) (run s y) = bracket x y
  path : ∀ s, Steps p V (count p)
    (fun f z => run s (copies (count p) f) (Sum.inl z))

attribute [instance] Machine.size

def kept (M : Machine p V) (s : Plan p V) (f : V → ℂ) (z : Triple p) :=
  M.run s (copies (count p) f) (Sum.inl z)

def instrument (M : Machine p V) :
    Instrument (Inputs p V) (Plan p V) (fun s => Triple p ⊕ M.reject s) where
  op s := normal (Plan p V) • M.run s
  complete x y := by
    letI := has_plan p V
    have k (s : Plan p V) :
        bracket (normal (Plan p V) • M.run s x) (normal (Plan p V) • M.run s y)
        = (conj (normal (Plan p V))*normal (Plan p V))*bracket x y := by
      rw [← M.iso s x y]
      unfold bracket
      rw [Finset.mul_sum]
      exact sum_congr rfl (fun a _ => by simp only [Pi.smul_apply,smul_eq_mul,map_mul];ring)
    simp only [LinearMap.smul_apply,k]
    rw [← Finset.sum_mul]
    change _ = bracket (fun _ : Plan p V => normal (Plan p V))
      (fun _ => normal (Plan p V)) * _
    rw [level,one_mul]

def probability (M : Machine p V) (f : V → ℂ) :=
  ∑ s : Plan p V, ‖normal (Plan p V)‖^2 * mass (kept M s f)

def rejected (M : Machine p V) (f : V → ℂ) :=
  ∑ s : Plan p V, ‖normal (Plan p V)‖^2 *
    mass (fun b => M.run s (copies (count p) f) (Sum.inr b))

theorem accounting (M : Machine p V) (f : V → ℂ) (hf : mass f = 1) :
    0 ≤ probability M f ∧ 0 ≤ rejected M f ∧ probability M f + rejected M f = 1 := by
  letI := has_plan p V
  refine ⟨sum_nonneg (fun j _ => mul_nonneg (sq_nonneg _) (mass_nonneg _)),
    sum_nonneg (fun j _ => mul_nonneg (sq_nonneg _) (mass_nonneg _)),?_⟩
  have h (s : Plan p V) : mass (M.run s (copies (count p) f)) = 1 := by
    rw [mass_re,M.iso,← mass_re,mass_copies,hf,one_pow]
  have e : probability M f + rejected M f = ∑ _s : Plan p V, ‖normal (Plan p V)‖^2 := by
    unfold probability rejected
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl (fun s _ => ?_)
    rw [← mul_add]
    have t := h s
    unfold mass at t
    rw [Fintype.sum_sum_type] at t
    unfold kept mass
    rw [t,mul_one]
  rw [e,sum_const,card_univ,nsmul_eq_mul,mul_comm,normal_sq]

theorem normalized_extraction (odd : p ≠ 2) :
    ∃ M : Machine p V,
      (∀ (s : Plan p V) (f : V → ℂ), ∃ a : ℂ, ∀ z, kept M s f z = a*cubic z) ∧
      (∀ f : V → ℂ, mass f = 1 → ¬ Ray p f →
        0 < probability M f ∧ probability M f ≤ 1) ∧
      (∀ S : Set (V → ℂ), IsCompact S → (∀ f ∈ S, mass f = 1 ∧ ¬ Ray p f) →
        ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ ∀ f ∈ S, q ≤ probability M f) := by
  letI := has_plan p V
  have b (s : Plan p V) := to_steps (number s)
  choose c nz path using b
  let Y (s : Plan p V) := Classical.choice (complete (path s))
  let H (s : Plan p V) (f : Fin (count p) → V → ℂ) := join ((Y s).ok f) ((Y s).bad f)
  have eg (s : Plan p V) (f w) : bracket (H s f) (H s w) = ∏ i, bracket (f i) (w i) := by
    unfold H
    rw [joined,(Y s).gram]
  have ev (s : Plan p V) (f : V → ℂ) (z : Triple p) :
      linearize (H s) (copies (count p) f) (Sum.inl z) = c s*play s f z := by
    change linearize (H s) (box (fun _ => f)) _ = _
    rw [on_product _ (eg s)]
    simp only [H,join,Sum.elim_inl,(Y s).diagonal]
  let M : Machine p V := {
    reject := fun s => (Y s).R
    run := fun s => linearize (H s)
    iso := fun s => isometry (H s) (eg s)
    path := fun s => by simp only [ev]; exact path s }
  have scalar (s : Plan p V) (f : V → ℂ) (z) : kept M s f z = c s*play s f z := ev s f z
  have pos (f : V → ℂ) (hf : mass f = 1) : f ≠ 0 := by
    rintro rfl
    simp [mass] at hf
  refine ⟨M,?_,?_,?_⟩
  · intro s f
    obtain ⟨a,ha⟩ := (extraction odd).2.2.1 s f
    exact ⟨c s*a,fun z => by rw [scalar,ha,mul_assoc]⟩
  · intro f hf no
    obtain ⟨s,a,pa,ha⟩ := (extraction odd).2.2.2 f (pos f hf) no
    obtain ⟨_,h,e⟩ := accounting M f hf
    refine ⟨?_,by linarith⟩
    have w : 0 < ‖normal (Plan p V)‖^2 :=
      pow_pos (norm_pos_iff.mpr (normal_ne _)) _
    refine sum_pos' (fun j _ => mul_nonneg w.le (mass_nonneg _))
      ⟨s,mem_univ s,mul_pos w ?_⟩
    refine sum_pos' (fun j _ => sq_nonneg _) ⟨0,mem_univ 0,?_⟩
    rw [scalar,ha]
    exact pow_pos (norm_pos_iff.mpr (mul_ne_zero (nz s) (mul_ne_zero pa (char_ne _ _)))) _
  · intro S comp good
    let weight (s : Plan p V) := ‖normal (Plan p V)‖^2 * ‖c s‖^2
    have pw (s : Plan p V) : 0 < weight s :=
      mul_pos (pow_pos (norm_pos_iff.mpr (normal_ne _)) _) (pow_pos (norm_pos_iff.mpr (nz s)) _)
    obtain ⟨q,pq,lq,lo⟩ := uniform odd weight pw S comp
      (fun f hf => ⟨pos f (good f hf).1,(good f hf).2⟩)
    refine ⟨q,pq,lq,fun f hf => (lo f hf).trans (le_of_eq ?_)⟩
    simp only [yieldOn,weight,probability,mass,scalar,norm_mul,mul_pow,mul_assoc,mul_sum]

end
end RegisterPath
#print axioms RegisterPath.instrument
#print axioms RegisterPath.accounting
#print axioms RegisterPath.normalized_extraction
