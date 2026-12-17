import AbelBound
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
open Real Postselect
open Fidelity (joint power)
variable {L I : Type} [Fintype I] [Fintype L] {d n k p : ℕ} {a b γ : ℝ}

variable {u : Y → ℂ} {w : X × Y → ℂ}

def bra {X Y : Type} [Fintype X] (f : X → ℂ) : Op (X × Y) Y where
  toFun := cut f
  map_add' _ _ := by funext z; simp [cut,bracket,column,mul_add,sum_add_distrib]
  map_smul' _ _ := by funext z; simp [cut,bracket,column,mul_sum,mul_left_comm]

omit [Fintype Y] [AddCommGroup X] [AddCommGroup Y] in
theorem cut_pair (f g : X → ℂ) (u : Y → ℂ) :
    cut f (pair g u) = bracket f g • u := by
  funext y
  simp [cut,bracket,pair,column,sum_mul,mul_assoc]

omit [AddCommGroup X] [AddCommGroup Y] in
theorem overlap_cut (f : X → ℂ) (u : Y → ℂ) (w : X × Y → ℂ) :
    bracket (pair f u) w=bracket u (cut f w) := by
  rw [bracket,Fintype.sum_prod_type_right,bracket]
  refine sum_congr rfl fun y _ => ?_
  simp only [cut,bracket,column,pair,mul_sum,map_mul]
  exact sum_congr rfl fun _ _ => by ring

omit [AddCommGroup X] [AddCommGroup Y] in
theorem mass_cut (f : X → ℂ) (w : X × Y → ℂ) : mass (cut f w) ≤ mass f*mass w := by
  have t := sum_le_sum (s:=univ) (fun y _ => Fidelity.cauchy f (column w y))
  rw [← mul_sum,show (∑ y,mass (column w y))=mass w by
    simp only [mass,column,Fintype.sum_prod_type_right]] at t
  exact t

theorem cut_terms (h : (Fintype.card X).Coprime (Fintype.card Y)) (f : X → ℂ)
    (hw : Decomposes (dict (X × Y)) L w) : Decomposes (dict Y) L (cut f w) := by
  obtain ⟨g,e,t⟩ := hw
  refine ⟨fun i => bra f (g i),fun i => ?_,by rw [← map_sum,t];rfl⟩
  change cut f (g i) ∈ dict Y
  rcases e i with z|r
  · rw [z];exact Or.inl ((bra f).map_zero)
  obtain ⟨a,b,_,hb,eq⟩ := (coprime_split h).factor r
  rw [eq,cut_pair]
  by_cases z : bracket f a=0
  · exact Or.inl (by rw [z,zero_smul])
  exact Or.inr (hb.scale z)

theorem rank_cut (h : (Fintype.card X).Coprime (Fintype.card Y)) (f : X → ℂ)
    (w : X × Y → ℂ) : rank (cut f w) ≤ rank w := by
  simpa only [Fintype.card_fin] using rank_le (cut_terms h f (rank_spec w))

theorem Bound.contract (hb : Bound u b) (hn : 0≤b)
    (h : (Fintype.card X).Coprime (Fintype.card Y)) (hf : mass f=1) :
    Bound (pair f u) b := by
  intro L _ v hv
  rw [overlap_cut]
  exact (hb L _ (cut_terms h f hv)).trans (mul_le_mul_of_nonneg_left
    ((mass_cut f v).trans_eq (by rw [hf,one_mul])) (by positivity))

end
end AbelPauli
#print axioms AbelPauli.rank_cut
#print axioms AbelPauli.mass_cut
#print axioms AbelPauli.Bound.contract
