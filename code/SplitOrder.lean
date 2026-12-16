import LocalizedWeights
open Finset ComplexConjugate
namespace SplitSquares
noncomputable section
variable {X I : Type} [Fintype X] [Fintype I] {p : ℕ}
variable {S : Subring (X → ℂ)} {D : Subring ℝ}

/-- Coordinates of a full order in a product of complex fields. The basis
    is real-linear and carries the order exactly to the localized lattice. -/
structure Chart (D : Subring ℝ) (S : Subring (X → ℂ)) (I : Type) [Fintype I] where
  coord : (X → ℂ) ≃L[ℝ] (I → ℝ)
  mem : ∀ z, z ∈ S ↔ ∀ i, coord z i ∈ D
  star_mem : ∀ z ∈ S, star z ∈ S
  half : X → ℂ
  integral : half ∈ S
  trace : half + star half = 1

variable (E : Chart D S I)

include E in
omit [Fintype X] in
theorem scalar_mem (u : ℝ) (hu : u ∈ D) (z : X → ℂ) (hz : z ∈ S) :
    u • z ∈ S := by
  rw [E.mem,map_smul]
  exact fun i => D.mul_mem hu ((E.mem z).mp hz i)

include E in
omit [Fintype X] in
theorem order_dense (d : Local D p) : Dense (S : Set (X → ℂ)) := by
  have r : DenseRange (fun x : D => (x.val : ℝ)) := by
    apply (local_dense d).mono
    exact fun x hx => ⟨⟨x,hx⟩,rfl⟩
  have v := DenseRange.piMap (X:=fun _ : I => D) (Y:=fun _ : I => ℝ)
    (f:=fun _ => (fun x : D => (x.val : ℝ))) (fun _ => r)
  have b := E.coord.symm.surjective.denseRange.comp v E.coord.symm.continuous
  apply b.mono
  rintro _ ⟨u,rfl⟩
  rw [SetLike.mem_coe,E.mem,Function.comp_apply,E.coord.apply_symm_apply]
  exact fun i => (u i).property

variable [DecidableEq I]

def basis (i : I) := E.coord.symm (Pi.single i 1)

omit [Fintype X] in
theorem basis_mem (i : I) : basis E i ∈ S := by
  rw [E.mem,basis,E.coord.apply_symm_apply]
  intro j
  by_cases h : j=i <;> simp [Pi.single_apply,h]

omit [Fintype X] in
theorem expand (v : X → ℂ) : ∑ i, (E.coord v i) • basis E i = v := by
  apply E.coord.injective
  rw [map_sum]
  funext i
  simp [basis,Pi.single_apply,Finset.sum_apply]

def pad := (1 : X → ℂ) + ∑ i, sq (basis E i)

omit [Fintype X] in
theorem pad_mem : pad E ∈ S :=
  S.add_mem S.one_mem (S.sum_mem (fun i _ =>
    S.mul_mem (E.star_mem _ (basis_mem E i)) (basis_mem E i)))

omit [Fintype X] in
theorem real_pad : star (pad E)=pad E := by simp [pad,sq,star_sum,mul_comm]

omit [Fintype X] in
theorem sums {f : I → X → ℂ} (h : ∀ i, Squares S (f i)) :
    Squares S (∑ i, f i) := by
  suffices ∀ t : Finset I, Squares S (∑ i ∈ t, f i) from this univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero_squares
  | insert i s hi ih => rw [sum_insert hi]; exact Squares.add (h i) ih

omit [Fintype X] in
theorem correct (d : Local D p) (r : ℝ) (hr : r ∈ D) (v : X → ℂ)
    (hv : v ∈ S) (sym : star v = v)
    (small : ∑ i, |E.coord (E.half*v) i| ≤ r) :
    Squares S (r • pad E + v) := by
  let a := E.coord (E.half*v)
  have ha (i : I) : a i ∈ D := (E.mem _).mp (S.mul_mem E.integral hv) i
  have ar (i : I) : |a i| ∈ D := by
    rcases le_total 0 (a i) with h|h
    · rw [abs_of_nonneg h]; exact ha i
    · rw [abs_of_nonpos h]; exact D.neg_mem (ha i)
  have b (i : I) := one_term d (scalar_mem E) r (a i) hr (ha i)
    ((single_le_sum (f:=fun j => |a j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans small)
      (basis E i) (basis_mem E i)
  have e : ∑ i, a i • (basis E i + star (basis E i)) = v := by
    have s : ∑ i, a i • basis E i = E.half*v := expand E _
    have t := congrArg star s
    rw [star_mul,sym] at t
    calc
      _ = (∑ i, a i • basis E i) + star (∑ i, a i • basis E i) := by
        rw [star_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        funext j
        simp [Complex.real_smul,mul_add]
      _ = v := by rw [t,s,mul_comm v,← add_mul,E.trace,one_mul]
  have rem := weighted d (scalar_mem E) (r - ∑ i, |a i|)
    (D.sub_mem hr (D.sum_mem (fun i _ => ar i))) (sub_nonneg.mpr small)
    (1:X → ℂ) S.one_mem
  have p := Squares.add rem (sums b)
  rw [sum_add_distrib,sum_add_distrib,e] at p
  convert p using 1
  funext j
  simp [pad,sq,Finset.sum_apply,Complex.real_smul,Complex.ofReal_sum,← Finset.mul_sum]
  ring

end
end SplitSquares

