import GaussDelta
open Finset AffinePhase PauliLine PrimeFourier ComplexConjugate
namespace Gauss
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {V H : Type} [AddCommGroup V] [AddCommGroup H]
    [Module (ZMod p) V] [Module (ZMod p) H] [Fintype H]

theorem derivative {q : V → F} (hq : Quadratic q) (v : V) :
    ∃ (l : V →ₗ[F] F) (b : F), ∀ x, q (x+v) - q x = b + l x := by
  obtain ⟨B,t,e⟩ := hq
  refine ⟨primeLinear (fun x => B x v + B v x) (by
    intros; simp only [map_add, LinearMap.add_apply]; ring),q v-q 0,?_⟩
  intro x
  change _ = q v-q 0+(B x v + B v x)
  rw [e (x+v),e x,e v]
  simp only [map_add,LinearMap.add_apply]
  ring

omit [Module (ZMod p) V] [Module (ZMod p) H] in
theorem lift_shift (q : V × H → F) (o d : V)
    (ho : (∑ k, χ (q (o,k))) ≠ 0) (hd : (∑ k, χ (q (o+d,k))) ≠ 0) :
    ∃ h, (∑ k, χ (q (o+d,k+h)-q (o,k))) ≠ 0 := by
  suffices e : (∑ h, ∑ k, χ (q (o+d,k+h)-q (o,k))) =
      (∑ k, χ (q (o+d,k))) * conj (∑ k, χ (q (o,k))) by
    have hn : (∑ h, ∑ k, χ (q (o+d,k+h)-q (o,k))) ≠ 0 := by
      rw [e]
      exact mul_ne_zero hd (fun hz => ho ((starRingEnd ℂ).injective
        (hz.trans (map_zero _).symm)))
    obtain ⟨h,_,hh⟩ := exists_ne_zero_of_sum_ne_zero hn
    exact ⟨h,hh⟩
  rw [sum_comm,map_sum,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [sum_mul]
  apply Fintype.sum_equiv (Equiv.addLeft k)
  intro h
  simp [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]

theorem Form.shift {f : V → ℂ} (hf : Form p f) (odd : (2:F) ≠ 0)
    (o d : V) (ho : f o ≠ 0) (hd : f (o+d) ≠ 0) : d ∈ shifts p f := by
  obtain ⟨J,aj,mj,fj,q,c,hq,e⟩ := hf
  rw [e] at ho hd
  obtain ⟨h,hh⟩ := lift_shift q o d (right_ne_zero_of_mul ho) (right_ne_zero_of_mul hd)
  obtain ⟨l,b,hl⟩ := derivative (quadratic_of_second odd q hq) (d,h)
  have deriv (x k) : q (x+d,k+h) - q (x,k) = b + l (x,k) := hl (x,k)
  simp only [deriv] at hh
  have kill (j : J) : l (0,j) = 0 := by
    by_contra no
    apply hh
    apply vanishes _ j (χ (l (0,j)))
    · exact fun a => no (ZMod.injective_stdAddChar (a.trans (AddChar.map_zero_eq_one _).symm))
    · intro k
      dsimp only
      rw [show (o,k+j) = (0,j)+(o,k) by simp [add_comm],map_add l,
        show b+(l (0,j)+l (o,k))=l (0,j)+(b+l (o,k)) by abel,AddChar.map_add_eq_mul]
  let r : V →ₗ[F] F := l.comp (LinearMap.inl F V J)
  refine ⟨r,χ b,char_ne _ _,?_⟩
  intro x
  rw [e,e x,mul_left_comm,mul_sum,mul_sum,mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight h).symm
  intro k
  let j := (Equiv.addRight h).symm k
  have hj : j+h=k := (Equiv.addRight h).apply_symm_apply _
  have t : q (x+d,k) = b+r x+q (x,j) := by
    rw [← sub_eq_iff_eq_add,← hj,deriv,
      show (x,j)=(x,0)+(0,j) by simp,map_add,kill,add_zero]
    rfl
  rw [t,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]

theorem Form.to_ray {f : V → ℂ} (hf : Form p f) (odd : (2:F) ≠ 0)
    (hn : f ≠ 0) : Ray p f := by
  obtain ⟨o,ho⟩ := Function.ne_iff.mp hn
  change f o ≠ 0 at ho
  have supp (d : V) : f (o+d) ≠ 0 ↔ d ∈ shifts p f := by
    refine ⟨hf.shift odd o d ho,?_⟩
    rintro ⟨l,c,hc,e⟩
    rw [e o]
    exact mul_ne_zero (mul_ne_zero hc (char_ne _ _)) ho
  refine ⟨hn,?_⟩
  intro g joint
  refine ⟨g o/f o,?_⟩
  funext x
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases hx : x-o ∈ shifts p f
  · obtain ⟨l,c,hc,e⟩ := hx
    have ht := joint _ _ _ hc e o
    have he := e o
    simp only [add_sub_cancel] at ht he
    rw [ht,he]
    field_simp
  · have empty : f x = 0 := by simpa using not_not.mp (mt (supp _).mp hx)
    rw [empty,mul_zero]
    simpa using supported o _ supp joint _ hx

theorem Form.to_stabilizer {f : V → ℂ} (hf : Form p f) (odd : (2:F) ≠ 0)
    (hn : f ≠ 0) : Stabilizer p f := of_ray odd (hf.to_ray odd hn)
end
end Gauss
#print axioms Gauss.Form.to_stabilizer
