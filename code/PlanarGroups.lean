import PlanarShared
import PlanarMask
open Finset Real
open scoped Classical
namespace Planar
noncomputable section
variable {F Q R I E : Type} {m : ℕ}

theorem group_price [Fintype F] [Fintype Q] [Fintype R] [Nonempty R] [Nonempty F]
    {g : Legs Q R} {s c d : ℝ} {u : Corner} (r : FourChart u)
    {S : Finset (Fin m)} {K : Fin m → Kernel (Pair F)}
    (ok : CoverTest s c d)
    (cost : ∀ i ∈ S, r.val (site (K i)) ≤ exp (4*dim F/u.wid-c))
    {B : Finset E} (U : E → MatrixAt Q (Data F m))
    (good : ∀ e ∈ B, ∃ D ⊆ S, (D.card:ℝ) ≤ s*S.card ∧
      ∀ T : Finset (Fin m), D ⊆ T → Shared g (S \ T) K (U e)) :
    r.val (pack (∑ e ∈ B, U e)) ≤
      exp ((4*m*dim F+2*dim R)/u.wid) * (((m:ℝ)+1)*exp (-d*S.card)) := by
  have hm : S.card ≤ m := by simpa using card_le_univ S
  obtain ⟨C,_,cov,bnd⟩ := mask_cover ok S hm
  have hs (e) (he : e ∈ B) : ∃ T ∈ C, Shared g (S \ T) K (U e) := by
    obtain ⟨D,sd,hd,up⟩ := good e he
    obtain ⟨T,hT,hD⟩ := cov D sd hd
    exact ⟨T,hT,up _ hD⟩
  choose! tag htag hshare using hs
  let terms (T : Finset (Fin m)) := ∑ e ∈ B with tag e=T, U e
  have dec : (∑ e ∈ B, U e) = ∑ T ∈ C, terms T :=
    (sum_fiberwise_of_maps_to htag U).symm
  have eq (T : Finset (Fin m)) : Shared g (S \ T) K (terms T) := by
    refine Shared.sum ?_
    intro e he
    obtain ⟨heB,eq⟩ := mem_filter.mp he
    subst T
    exact hshare e heB
  rw [dec,pack_sum]
  apply (r.sum _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left bnd (exp_pos _).le)
  rw [Finset.mul_sum]
  refine sum_le_sum ?_
  intro T _
  rw [maskPrice,← exp_add,neg_mul,← sub_eq_add_neg]
  exact (eq T).charge r (fun i hi => cost i (mem_sdiff.mp hi).1)

structure Groups (Q I R : Type) where
  keys : Finset I
  key : Pair Q → I
  proper : ∀ q, key q ∈ keys ↔ q.1 ≠ q.2
  legs : I → Legs Q R
  allows : ∀ q, (legs (key q)).allow q.1 ∧ (legs (key q)).permit q.2

def differences (Q : Type) [AddGroup Q] [Fintype Q] [DecidableEq Q] : Groups Q Q Q where
  keys := univ.erase 0
  key q := q.1-q.2
  proper q := by simp [sub_eq_zero]
  legs _ := free Q
  allows _ := ⟨trivial,trivial⟩

def ordered (Q : Type) [Fintype Q] [DecidableEq Q] : Groups Q (Pair Q) Unit where
  keys := univ.filter (fun q => q.1 ≠ q.2)
  key q := q
  proper q := by simp
  legs := fixed
  allows _ := ⟨rfl,rfl⟩

namespace Groups
variable {J X : Type} [Fintype E] [Fintype J] [Fintype X] {o : E}
    (g : Groups Q I R)
    (T : Phases E J o) (j : Pair J) (y : E → ℂ) (V U : E → Half Q X)

def portion (k : I) (e : Pair E) (z : Cell Q X) :=
  if g.key z.1=k then term T j y V U e z else 0

theorem assemble (pick : I → Pair E → Prop) :
    kept T j y V U (fun q => pick (g.key q)) =
      ∑ k ∈ g.keys, ∑ e ∈ univ.filter (pick k), g.portion T j y V U k e := by
  funext z
  simp only [kept,sum_apply,portion]
  by_cases h : g.key z.1 ∈ g.keys
  · rw [sum_eq_single_of_mem _ h]
    · simp [sum_filter,(g.proper _).mp h]
    · intro k _ hk
      simp [hk.symm]
  · have eq : z.1.1=z.1.2 := not_not.mp (mt (g.proper _).mpr h)
    simp only [eq,ne_eq,not_true_eq_false,false_and,if_false,sum_const_zero]
    symm
    apply sum_eq_zero
    intro k hk
    have hne : g.key z.1 ≠ k := by rintro rfl; contradiction
    simp [hne]

end Groups
end
end Planar
#print axioms Planar.group_price
#print axioms Planar.Groups.assemble

