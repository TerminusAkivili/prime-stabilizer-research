import ExactRadical
import SynthRadical
import ThreeSquares
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
namespace Qubit
open Weyl (Register)
open Complex
variable {d l : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

theorem gaussian {z : ℂ} (h : z∈K 2) : ∃ a b : ℚ,z=(a:ℂ)+(b:ℂ)*I := by
  obtain ⟨n,v,k⟩ := clear (root_whole 2) h
  obtain ⟨a,b,e⟩ := basis_pair (.inl rfl) k
  refine ⟨(a:ℚ)/n,(b:ℚ)/n,?_⟩
  change (n:ℂ)*z=a+b*I at e
  push_cast
  have t : (n:ℂ)≠0 := by exact_mod_cast v.ne'
  field_simp
  linear_combination e

theorem real_gaussian (h : z∈K 2) (e : z=conj z) : ∃ a : ℚ,z=(a:ℂ) := by
  obtain ⟨a,b,r⟩ := gaussian h
  refine ⟨a,?_⟩
  rw [r] at e ⊢
  rw [map_add,map_mul,map_ratCast,map_ratCast,conj_I] at e
  linear_combination e/2

theorem outside (u : 1<d) (h : Squarefree d) : surd d∉K 2 := by
  intro g
  obtain ⟨a,e⟩ := real_gaussian g (surd_conj d).symm
  have t : ¬ IsSquare d := by
    rintro ⟨x,r⟩
    have b := Nat.isUnit_iff.mp (h x (dvd_of_eq r.symm))
    rw [r,b] at u;omega
  exact (irrational_sqrt_natCast_iff.mpr t).ne_rat a
    (by simpa [surd] using congrArg Complex.re e)

theorem ratio_out {a b x y w : ℂ} (u : w∉K 2) (m : x∈K 2) (n : y∈K 2)
    (h : x*a+y*b=w*a) (e : a≠0) : b/a∉K 2 := by
  intro k
  apply u
  have t : w=x+y*(b/a) := by
    apply mul_right_cancel₀ e
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ e,h]
  rw [t];exact (K 2).add_mem m ((K 2).mul_mem n k)

theorem compare_pair {a b x y u v : ℂ} (n : a≠0) (t : b/a∉K 2)
    (mx : x∈K 2) (my : y∈K 2) (mu : u∈K 2) (mv : v∈K 2)
    (h : x*a+y*b=u*a+v*b) : x=u ∧ y=v := by
  have p : y=v := by
    by_contra r
    apply t
    have k : b/a=(u-x)/(y-v) := by
      apply (div_eq_div_iff n (sub_ne_zero.mpr r)).mpr
      linear_combination h
    rw [k]
    exact (K 2).div_mem ((K 2).sub_mem mu mx) ((K 2).sub_mem my mv)
  rw [p] at h
  exact ⟨mul_right_cancel₀ n (add_right_cancel h),p⟩

theorem change_index (e : X ≃ Y) {c : Y → ℂ} (h : Witness L c z) :
    Witness L (fun i => c (e i)) z := by
  obtain ⟨A,m,f,g⟩ := h
  exact ⟨fun i j => A (e i) (e j),fun _ _ => m _ _,
    fun i => (e.sum_comp (fun j => A (e i) j*c j)).trans (f _),
    fun i => (e.sum_comp (fun j => conj (A j (e i))*c j)).trans (g _)⟩

theorem zero_qubits [Unique X] {c : X → ℂ} (h : c≠0) (w : Witness L c z) : z∈L := by
  obtain ⟨A,m,f,_⟩ := w
  obtain ⟨i,e⟩ := Function.ne_iff.mp h
  have k := f i
  rw [Fintype.sum_unique,show (default:X)=i from Subsingleton.elim _ _] at k
  exact (mul_right_cancel₀ (show c i≠0 from e) k) ▸ m i i

end Qubit

end
end Synthesis
#print axioms Synthesis.Qubit.outside
#print axioms Synthesis.Qubit.compare_pair
#print axioms Synthesis.Qubit.zero_qubits
