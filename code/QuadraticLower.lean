import QuadraticField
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

theorem traceless {a b x y z w : ℂ} (h : surd d∉K 2) (n : a≠0)
    (mx : x∈K 2) (my : y∈K 2) (mz : z∈K 2) (mw : w∈K 2)
    (f : x*a+y*b=surd d*a) (g : z*a+w*b=surd d*b)
    (u : conj x*a+conj z*b=surd d*a) :
    x=conj x ∧ y=conj z ∧ w= -x ∧ x^2+y*z=d := by
  have t := ratio_out h mx my f n
  obtain ⟨p,q⟩ := compare_pair n t mx my (K_star mx) (K_star mz) (f.trans u.symm)
  have r : y≠0 := by
    intro e
    rw [e,zero_mul,add_zero] at f
    exact h ((mul_right_cancel₀ n f) ▸ mx)
  have a₁ := (K 2).add_mem ((K 2).pow_mem mx 2) ((K 2).mul_mem my mz)
  have a₂ := (K 2).mul_mem ((K 2).add_mem mx mw) my
  have v : (x^2+y*z)*a+(x+w)*y*b=(d:ℂ)*a+0*b := by
    linear_combination (x+surd d)*f + y*g + a*(surd_sq d)
  obtain ⟨eq,e⟩ := compare_pair n t a₁ a₂ (by simp : (d:ℂ)∈K 2) (K 2).zero_mem v
  exact ⟨p,q,eq_neg_of_add_eq_zero_left ((add_comm w x).trans ((mul_eq_zero.mp e).resolve_right r)),eq⟩

theorem one_qubit {c : Bit → ℂ} (h : surd d∉K 2) (e : c≠0)
    (g : Witness (K 2) c (surd d)) : ∃ a b t : ℚ,a^2+b^2+t^2=(d:ℚ) := by
  obtain ⟨A,m,f,u⟩ := g
  simp only [sum_two,surd_conj] at f u
  have n : c 0≠0 := by
    intro k
    have l : c 1≠0 := by
      intro r
      apply e;funext i;rcases split i with rfl|rfl
      · exact k
      · exact r
    have q := f 1
    rw [k,mul_zero,zero_add] at q
    exact h ((mul_right_cancel₀ l q) ▸ m 1 1)
  obtain ⟨p,q,_,v⟩ := traceless h n (m 0 0) (m 0 1) (m 1 0) (m 1 1) (f 0) (f 1) (u 0)
  obtain ⟨a,r⟩ := real_gaussian (m 0 0) p
  obtain ⟨b,t,w⟩ := gaussian (m 1 0)
  refine ⟨a,b,t,?_⟩
  rw [r,q,w,map_add,map_mul,map_ratCast,map_ratCast,conj_I] at v
  have j : (a:ℂ)^2+(b:ℂ)^2+(t:ℂ)^2=d := by
    linear_combination v + (t:ℂ)^2 * I_sq
  exact_mod_cast j

theorem one_impossible {c : X → ℂ} (t : Fintype.card X=2) (u : 1<d) (h : Squarefree d)
    (r : d%8=7) (n : c≠0) (v : Witness (K 2) c (surd d)) : False := by
  let a : Bit ≃ X := Fintype.equivOfCardEq ((ZMod.card _).trans t.symm)
  have b : (fun i => c (a i))≠0 := fun e => n (funext fun x => by
    simpa using congrFun e (a.symm x))
  obtain ⟨x,y,z,w⟩ := one_qubit (outside u h) b (change_index a v)
  exact Deterministic.obstruction d (by exact_mod_cast r) x y z (by exact_mod_cast w)

end Qubit

end
end Synthesis
#print axioms Synthesis.Qubit.traceless
#print axioms Synthesis.Qubit.one_qubit
#print axioms Synthesis.Qubit.one_impossible
