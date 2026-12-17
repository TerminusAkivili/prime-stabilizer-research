import PlanarFour
open Finset Real RankTransfer
open scoped Classical
namespace Planar
noncomputable section
variable {Q R F I : Type} {m : ℕ}

/-- The two control legs are either both free or both fixed to specified
basis vectors. These maps allow different fixed values on the two legs. -/
structure Legs (Q R : Type) where
  read : Q → R
  row : R → Q
  col : R → Q
  allow : Q → Prop
  permit : Q → Prop
  row_ok : ∀ q, allow q → row (read q) = q
  col_ok : ∀ q, permit q → col (read q) = q

def free (Q : Type) : Legs Q Q := ⟨id,id,id,fun _ => True,fun _ => True,
  fun _ _ => rfl,fun _ _ => rfl⟩

def fixed (x : Pair Q) : Legs Q Unit :=
  ⟨fun _ => (),fun _ => x.1,fun _ => x.2,fun q => x.1=q,fun q => x.2=q,
    fun _ h => h,fun _ h => h⟩

def restrictData (S : Finset (Fin m)) (x : Data F m) : S → Pair F := fun i => x i.val

def Shared (g : Legs Q R) (S : Finset (Fin m)) (K : Fin m → Kernel (Pair F))
    (T : MatrixAt Q (Data F m)) : Prop :=
  ∃ V : MatrixAt R (↥(Sᶜ) → Pair F), ∀ q : Pair Q, ∀ x y : Data F m,
    T (q,x,y) = (if g.allow q.1 then (1:ℂ) else 0)*(if g.permit q.2 then 1 else 0)*
      ((∏ i ∈ S, K i (x i) (y i)) *
      V ((g.read q.1,g.read q.2),restrictData Sᶜ x,restrictData Sᶜ y))

variable {g : Legs Q R} {S : Finset (Fin m)} {K : Fin m → Kernel (Pair F)}

theorem Shared.sum {s : Finset I} {T : I → MatrixAt Q (Data F m)}
    (h : ∀ i ∈ s, Shared g S K (T i)) : Shared g S K (∑ i ∈ s, T i) := by
  unfold Shared at h ⊢
  choose! V hv using h
  refine ⟨∑ i ∈ s, V i,fun q x y => ?_⟩
  simp only [sum_apply,mul_sum]
  exact sum_congr rfl (fun i hi => hv i hi q x y)

theorem Shared.zero : Shared g S K 0 := by
  refine ⟨0,fun q x y => ?_⟩
  simp

theorem common {T : MatrixAt Q (Data F m)}
    (allowed : ∀ q x y, T (q,x,y) ≠ 0 → g.allow q.1 ∧ g.permit q.2)
    (factor : ∀ q : Pair Q, ∃ (a : ℂ) (U : Fin m → Kernel (Pair F)),
      (∀ i ∈ S, ∃ z : ℂ, ∀ x y, U i x y = z*K i x y) ∧
      ∀ x y, T (q,x,y) = a * ∏ i, U i (x i) (y i)) :
    Shared g S K T := by
  choose a U hu ha using factor
  choose! z hz using hu
  let V (q : Pair Q) (x y : ↥(Sᶜ) → Pair F) :=
    a q * (∏ i ∈ S, z q i) * ∏ i : ↥(Sᶜ), U q i.val (x i) (y i)
  refine ⟨fun v => V (g.row v.1.1,g.col v.1.2) v.2.1 v.2.2,fun q x y => ?_⟩
  by_cases ok : g.allow q.1 ∧ g.permit q.2
  · simp only [if_pos ok.1,if_pos ok.2,g.row_ok _ ok.1,g.col_ok _ ok.2,Prod.mk.eta]
    have eq : (∏ i ∈ S, U q i (x i) (y i)) =
        (∏ i ∈ S, z q i)*(∏ i ∈ S, K i (x i) (y i)) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun i hi => hz q i hi _ _
    simp only [V,restrictData,one_mul]
    rw [ha,← prod_mul_prod_compl S,eq,prod_coe_sort (Sᶜ) (fun i => U q i (x i) (y i))]
    ring
  · have ht : T (q,x,y) = 0 := Classical.byContradiction (fun h => ok (allowed q x y h))
    rw [ht]
    by_cases h : g.allow q.1
    · simp [show ¬g.permit q.2 from fun hh => ok ⟨h,hh⟩]
    · simp [h]

variable [Fintype F] [Nonempty F] [Fintype Q] [Fintype R] [Nonempty R]

def pairedPack {J : Type} (T : MatrixAt R (J → Pair F)) :
    Four (R × (J → F)) (J → F) (R × (J → F)) (J → F) :=
  fun a b c d => T ((a.1,c.1),fun i => (a.2 i,b i),fun i => (c.2 i,d i))

theorem Shared.charge {T : MatrixAt Q (Data F m)} {u : Corner} (r : FourChart u)
    (h : Shared g S K T) {c : ℝ}
    (siteCost : ∀ i ∈ S, r.val (site (K i)) ≤ exp ((4*dim F)/u.wid-c)) :
    r.val (pack T) ≤ exp ((4*m*dim F+2*dim R)/u.wid-c*S.card) := by
  obtain ⟨V,hV⟩ := h
  let A := copies4 (fun i : S => site (K i))
  let B := pairedPack V
  let emb (a : Q × (Fin m → F)) :=
    ((fun i : S => a.2 i.val),g.read a.1,fun i : ↥(Sᶜ) => a.2 i.val)
  let cut (a : Fin m → F) :=
    ((fun i : S => a i.val),fun i : ↥(Sᶜ) => a i.val)
  let f (a : Q × (Fin m → F)) := if g.allow a.1 then (1:ℂ) else 0
  let j (a : Q × (Fin m → F)) := if g.permit a.1 then (1:ℂ) else 0
  have eq : pack T = pull4 (times4 A B) emb cut emb cut f (fun _ => 1) j (fun _ => 1) := by
    funext a b c d
    rw [pack,hV]
    simp only [pull4,times4,A,B,f,j,emb,cut,pairedPack,copies4,site,zip,mul_one]
    rw [prod_coe_sort S (fun i => K i (a.2 i,b i) (c.2 i,d i))]
    rfl
  rw [eq]
  refine (r.pull _ _ _ _ _ _ _ _ _).trans ?_
  rw [r.tensor]
  have ha : r.val A ≤ exp ((S.card:ℝ)*(4*dim F/u.wid-c)) := by
    unfold A
    rw [r.family,exp_nat_mul,← Fintype.card_coe S,← card_univ,← prod_const]
    exact prod_le_prod (fun _ _ => r.pos _) (fun i _ => siteCost i i.property)
  refine (mul_le_mul ha (r.center B) (r.pos B) (exp_pos _).le).trans ?_
  rw [← exp_add]
  apply exp_le_exp.mpr
  have le : S.card ≤ m := by simpa using card_le_univ S
  simp only [dim_prod,dim_fun,Fintype.card_coe,card_compl,Fintype.card_fin,
    Nat.cast_sub le]
  exact le_of_eq (by ring)
end
end Planar
#print axioms Planar.Shared.charge

