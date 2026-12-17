import AbelSix
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Postselect RegisterPath
variable {d : ℕ}

structure Herald (d : ℕ) (X : Type) [AddCommGroup X] [Fintype X] where
  p : ℕ
  [prime : Fact p.Prime]
  divisor : p ∣ d
  map : Op (Fin (unitsNeeded p) → X) (Triple p)
  safe : Safe map
  correct : ∀ f : X → ℂ, ∃ c : ℂ, map (copies (unitsNeeded p) f) = c • Planar.cubicUnit p

attribute [instance] Herald.prime

theorem has_herald (e : ∀ x : X,d • x=0) (hn : f≠0) (nr : ¬Ray f) :
    ∃ H : Herald d X,H.map (copies (unitsNeeded H.p) f) ≠0 := by
  obtain ⟨M⟩ := one_copy X
  obtain ⟨i,hi,ne⟩ := M.covers f hn nr
  obtain ⟨B,hB,n⟩ := prime_filter (M.prime i).val hi ne
  let T := together (I:=Fin (unitsNeeded (M.prime i).val)) (fun _ => M.branch i)
  have k : Safe T := by
    have t := together_safe (I:=Fin (unitsNeeded (M.prime i).val)) (fun _ => M.branch i)
      (fun _ => (M.path i).safe)
    convert t using 1
  have t (v : X → ℂ) : T (copies (unitsNeeded (M.prime i).val) v)=
      copies (unitsNeeded (M.prime i).val) (M.branch i v) :=
    together_on (fun _ => M.branch i) (fun _ => v)
  have ok (v : X → ℂ) : ∃ c : ℂ, B (T (copies (unitsNeeded (M.prime i).val) v)) =
      c • Planar.cubicUnit (M.prime i).val := by rw [t];exact hB.exactOn _
  refine ⟨⟨(M.prime i).val,(M.path i).power d e,B.comp T,hB.safe.comp k,ok⟩,?_⟩
  exact (congrArg B (t f)).symm ▸ n

/-- A Bell measurement of the input against the normalized Choi ray.
First subtract the first coordinate from the second, then Fourier transform
the first and read both coordinates. -/
def cnot (X Y : Type) [AddCommGroup X] [AddCommGroup Y] : X × X × Y ≃+ X × X × Y where
  toFun t := (t.1,t.2.1-t.1,t.2.2)
  invFun t := (t.1,t.2.1+t.1,t.2.2)
  left_inv t := by simp
  right_inv t := by simp
  map_add' x y := by simp;abel

def tap (v : X × Y → ℂ) : Op X (Dual X × X × Y) :=
  (extendOp (Clifford.fourier X).map.toLinearMap).comp
    ((Clifford.rename (cnot X Y)).map.toLinearMap.comp (attach v))

theorem tap_zero (K : X × Y → ℂ) (f : X → ℂ) :
    row (row (tap (Weyl.normalize K) f) 0) 0 =
      (normal X * (Weyl.amplitude K)⁻¹) • kernel K f := by
  funext y
  change normal X * ∑ x, (0:Dual X) x * (f x * Weyl.normalize K (0+x,y)) =
    (normal X * (Weyl.amplitude K)⁻¹) * ∑ x, K (x,y)*f x
  simp [Weyl.normalize,mul_sum,mul_assoc,mul_left_comm,mul_comm]


end
end AbelPauli
#print axioms AbelPauli.has_herald
#print axioms AbelPauli.tap_zero
