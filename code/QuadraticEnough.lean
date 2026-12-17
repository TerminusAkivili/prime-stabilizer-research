import QuadraticProbability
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
open Matrix

theorem Model.double [DecidableEq X] {A : Matrix X X ℂ} (h : Model d A) :
    Model d (fromBlocks A 0 0 A) := by
  refine ⟨h.entries.block zero_ring zero_ring h.entries,
    by simp [fromBlocks_conjTranspose,h.herm],?_,?_⟩
  · simp only [fromBlocks_multiply,h.square,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
    conv_rhs => rw [← fromBlocks_one,fromBlocks_smul,smul_zero]
  change ∑ i,(fromBlocks A 0 0 A) i i=0
  have t : ∑ i,A i i=0 := h.tr
  simp [Fintype.sum_sum_type,t]

theorem enough_model (v : Squarefree d) (b : length d≤n) :
    ∃ A : Matrix (Register 2 n) (Register 2 n) ℂ,Model d A := by
  induction n,b using Nat.le_induction with
  | base => exact optimal_model v
  | succ n _ ih =>
    obtain ⟨A,u⟩ := ih
    have e : Fintype.card (Register 2 n ⊕ Register 2 n)=Fintype.card (Register 2 (n+1)) := by
      rw [Fintype.card_sum,reg_size,reg_size,pow_succ,mul_two]
    exact ⟨_,u.double.relabel (Fintype.equivOfCardEq e)⟩

theorem exact_trial (u : 0<d) (v : Squarefree d) (b : length d≤n) (r : d+1≤2^l) :
    ∃ c : Register 2 n → ℂ,mass c=1 ∧ Attains c d (((d:ℝ)+1)/2^l) := by
  obtain ⟨A,h⟩ := enough_model v b
  obtain ⟨c,m,t⟩ := h.eigen u
  obtain ⟨k,W,a,g,j,e,w⟩ := flag_device (reg 2 n) h t r
  exact ⟨c,m,from_flags g j m e w⟩

theorem herald_iff (u : 1<d) (v : Squarefree d) : Herald d n ↔ length d≤n := by
  refine ⟨fun h => h.minimum u v,fun b => ?_⟩
  obtain ⟨l,r⟩ := pow_unbounded_of_one_lt (d+1) (by decide : 1<2)
  obtain ⟨c,m,w⟩ := exact_trial (by omega) v b r.le
  exact ⟨c,m,w.protocol (by positivity)⟩

theorem sure_iff (u : 1<d) (v : Squarefree d) :
    Sure d n ↔ length d≤n ∧ ∃ l : ℕ,d+1=2^l := by
  refine ⟨fun h => ⟨h.herald.minimum u v,h.power⟩,?_⟩
  rintro ⟨b,l,r⟩
  obtain ⟨c,m,w⟩ := exact_trial (by omega) v b r.le
  have a : (d:ℝ)+1=2^l := by exact_mod_cast r
  rw [a,div_self (by positivity)] at w
  exact ⟨c,m,w.sure m⟩

theorem quadratic (u : 1<d) (v : Squarefree d) :
    IsLeast {n | Herald d n} (length d) ∧
    ((∃ n,Sure d n) ↔ ∃ l : ℕ,d+1=2^l) ∧
    ((∃ n,Sure d n) → IsLeast {n | Sure d n} (length d)) := by
  have a (e : ∃ l : ℕ,d+1=2^l) : Sure d (length d) := (sure_iff u v).mpr ⟨le_rfl,e⟩
  exact ⟨⟨(herald_iff u v).mpr le_rfl,fun _ h => Herald.minimum h u v⟩,
    ⟨fun ⟨_,h⟩ => h.power,fun e => ⟨_,a e⟩⟩,
    fun ⟨_,h⟩ => ⟨a h.power,fun _ r => (Sure.herald r).minimum u v⟩⟩

end Qubit

end
end Synthesis
#print axioms Synthesis.Qubit.exact_trial
#print axioms Synthesis.Qubit.herald_iff
#print axioms Synthesis.Qubit.sure_iff
#print axioms Synthesis.Qubit.quadratic
