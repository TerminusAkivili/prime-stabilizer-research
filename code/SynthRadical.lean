import SynthRows
import Mathlib.NumberTheory.Real.Irrational
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
namespace Qubit
abbrev Bit := ZMod 2

def r : ℂ := Real.sqrt 2
def vec (x : ℂ) (i : Bit) := if i=0 then (1:ℂ) else x
def target := vec r
def borrowed := vec (1+r)

theorem split (i : Bit) : i=0 ∨ i=1 := bits i
theorem sum_two {T : Type} [AddCommMonoid T] (v : Bit → T) :
    ∑ i,v i=v 0+v 1 := by
  rw [show (univ:Finset Bit)={0,1} by decide,sum_pair (by decide : (0:Bit)≠1)]

@[simp] theorem vec_zero (x : ℂ) : vec x 0=1 := if_pos rfl
@[simp] theorem vec_one (x : ℂ) : vec x 1=x := if_neg one_ne_zero

theorem nz_vec (x : ℂ) : vec x≠0 := pivot_ne (vec_zero x)

@[simp] theorem r_sq : r^2=2 := by
  rw [r,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num),Complex.ofReal_ofNat]

@[simp] theorem r_bar : conj r=r := Complex.conj_ofReal _

theorem irrational_K : r∉K 2 := by
  intro h
  obtain ⟨d,n,g⟩ := clear (root_whole 2) h
  obtain ⟨a,b,e⟩ := basis_pair (.inl rfl) g
  have t := congrArg Complex.re e
  simp [r,lattice,root] at t
  apply irrational_sqrt_two.ne_rat ((a:ℚ)/(d:ℚ))
  push_cast
  exact (eq_div_iff (by exact_mod_cast n.ne')).mpr ((mul_comm _ _).trans t)

theorem compare {a b u v : ℂ} (ha : a∈K 2) (hb : b∈K 2) (hu : u∈K 2) (hv : v∈K 2)
    (e : a+b*r=u+v*r) : a=u ∧ b=v := by
  have k : b=v := by
    by_contra g
    apply irrational_K
    have eq : r=(u-a)/(b-v) := by
      apply (eq_div_iff (sub_ne_zero.mpr g)).mpr
      linear_combination e
    rw [eq]
    exact (K 2).div_mem ((K 2).sub_mem hu ha) ((K 2).sub_mem hb hv)
  rw [k] at e
  exact ⟨add_right_cancel e,k⟩

theorem no_witness : ¬ Witness (K 2) target r := by
  rintro ⟨A,m,u,v⟩
  have c := v 0
  have d := u 1
  simp only [sum_two,target,vec_zero,vec_one,mul_one,r_bar] at c d
  have l := (compare (m 1 0) (m 1 1) (by simp : (2:ℂ)∈K 2) (K 2).zero_mem
    (by simpa only [← pow_two,r_sq,zero_mul,add_zero] using d)).1
  rw [l] at c
  have q := (compare (K_star (m 0 0)) (K_star (by simp : (2:ℂ)∈K 2))
    (K 2).zero_mem (K 2).one_mem (by simpa only [zero_add,one_mul] using c)).2
  rw [map_ofNat] at q
  norm_num at q

theorem success_only :
    Protocol (cubes 2) target target false ∧ ¬Protocol (cubes 2) target target true := by
  have u : target 0=1 := vec_zero _
  have e := field_site 2
  constructor
  · apply ((cubic_field 2).postselected e e (nz_vec r) u).1.mpr
    intro i
    rcases split i with rfl|rfl
    · rw [u];exact (AllOutcomes.Multiplier (K 2) target).one_mem
    change r ∈ AllOutcomes.Multiplier (K 2) target
    let A (i j : Bit) : ℂ := if i=j then 0 else if i=0 then 1 else 2
    refine in_multiplier (A:=A) (fun i j => by unfold A;split_ifs <;> simp) (fun i => ?_)
    rcases split i with rfl|rfl <;> simp [sum_two,A,target,← pow_two]
  intro q
  exact no_witness ((normal_iff (fun _ => K_star)).mp
    ((cubic_field 2).normal_necessary e (nz_vec r) u q) 1)

end Qubit

end
end Synthesis
#print axioms Synthesis.Qubit.irrational_K
#print axioms Synthesis.Qubit.no_witness
#print axioms Synthesis.Qubit.success_only
