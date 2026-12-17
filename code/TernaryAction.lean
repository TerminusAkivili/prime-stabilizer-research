import TernaryFrame

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

def mark (x : V n) : ℤ := ∏ i, if x.1 i=0 ∧ x.2 i=0 then 2 else -1

structure Action (n : ℕ) where
  op : V n ≃ₗ[F] V n
  pair : ∀ x y, area (op x) (op y)=area x y
  keep : ∀ x, mark (op x)=mark x

def ident (n : ℕ) : Action n where
  op := LinearEquiv.refl F _
  pair _ _ := rfl
  keep _ := rfl

def Action.symm (P : Action n) : Action n where
  op := P.op.symm
  pair x y := by simpa using (P.pair (P.op.symm x) (P.op.symm y)).symm
  keep x := by simpa using (P.keep (P.op.symm x)).symm

theorem area_nondeg (v : V n) (h : ∀ w, area v w=0) : v=0 := by
  apply Prod.ext
  · funext j
    simpa [area,dot,Pi.single_apply] using h (0,Pi.single j 1)
  · funext j
    simpa [area,dot,Pi.single_apply] using h (Pi.single j 1,0)

theorem symp_bij (P : V n →ₗ[F] V n) (t : ∀ v w, area (P v) (P w)=area v w) :
    Function.Bijective P := by
  have h : Function.Injective P := by
    rw [injective_iff_map_eq_zero]
    intro v e
    apply area_nondeg
    intro w
    rw [← t,e]; simp [area,dot]
  exact ⟨h,Finite.injective_iff_surjective.mp h⟩

theorem read_perm {p : List ℕ} (h : permOK n p=true) :
    ∃ e : Equiv.Perm (Fin n),
      ∀ i, block (atN p i.val) = (e i).val ∧ legal (atN p i.val)=true := by
  obtain ⟨⟨sz,g⟩,c⟩ := (show (p.length=n ∧ p.all legal=true) ∧
    allN n (fun i => (p.map block).contains i)=true by
      simpa only [permOK,Bool.and_eq_true,beq_iff_eq] using h)
  let j (i : Fin n) : Fin n := if q : block (atN p i)<n then ⟨_,q⟩ else i
  have pre (i : Fin n) : ∃ u, j u=i ∧ block (atN p u)=i.val := by
    have b := allN_get c i.isLt
    simp only [List.contains_iff_mem,List.mem_map] at b
    obtain ⟨x,hx,e⟩ := b
    obtain ⟨t,ht,rfl⟩ := List.mem_iff_getElem.mp hx
    refine ⟨⟨t,by omega⟩,?_,?_⟩
    · simp [j,atN,List.getElem?_eq_getElem ht,e]
    · simpa [atN,List.getElem?_eq_getElem ht]
  have hj : Function.Bijective j := by
    have sj : Function.Surjective j := fun i => let ⟨u,hu,_⟩ := pre i; ⟨u,hu⟩
    exact ⟨Finite.injective_iff_surjective.mpr sj,sj⟩
  refine ⟨Equiv.ofBijective j hj,fun i => ⟨?_,List.all_eq_true.mp g _ (atN_mem (by omega))⟩⟩
  obtain ⟨u,e,t⟩ := pre (j i)
  rw [hj.1 e] at t
  exact t

def localX (a : ℕ) (x y : F) := tr a 0*x + tr a 1*y
def localZ (a : ℕ) (x y : F) := tr a 2*x + tr a 3*y

theorem legal_det {a : ℕ} (h : legal a=true) :
    tr a 0*tr a 3-tr a 1*tr a 2=1 := by
  unfold legal at h
  have p := congrArg (Nat.cast (R:=F)) (eq_of_beq h)
  simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at p
  rw [show (2:F) = -1 from by decide] at p
  simpa [tr,sub_eq_add_neg] using p

theorem local_area {a : ℕ} (h : legal a=true) (x y z w : F) :
    localX a x y*localZ a z w - localZ a x y*localX a z w=x*w-y*z := by
  unfold localX localZ
  linear_combination (x*w-y*z)*legal_det h

theorem local_iff {a : ℕ} (h : legal a=true) (x y : F) :
    (localX a x y=0 ∧ localZ a x y=0) ↔ (x=0 ∧ y=0) := by
  constructor
  · rintro ⟨b,c⟩
    exact ⟨by simpa [b,c] using (local_area h x y 0 1).symm,
      by simpa [b,c] using (local_area h x y 1 0).symm⟩
  · rintro ⟨rfl,rfl⟩;simp [localX,localZ]

def relabel (p : List ℕ) (e : Equiv.Perm (Fin n)) : V n →ₗ[F] V n where
  toFun v := (fun i => localX (atN p i) (v.1 (e i)) (v.2 (e i)),
              fun i => localZ (atN p i) (v.1 (e i)) (v.2 (e i)))
  map_add' v w := by ext i <;> simp [localX,localZ] <;> ring
  map_smul' x v := by ext i <;> simp [localX,localZ] <;> ring

theorem relabel_area {p : List ℕ} (e : Equiv.Perm (Fin n))
    (g : ∀ i : Fin n,legal (atN p i)=true) (x y : V n) :
    area (relabel p e x) (relabel p e y)=area x y := by
  rw [area_eq,area_eq,← Equiv.sum_comp e (fun i => x.1 i*y.2 i-x.2 i*y.1 i)]
  exact sum_congr rfl fun i _ => local_area (g i) _ _ _ _

theorem relabel_mark {p : List ℕ} (e : Equiv.Perm (Fin n))
    (g : ∀ i : Fin n,legal (atN p i)=true) (x : V n) :
    mark (relabel p e x)=mark x := by
  rw [mark,mark,← Equiv.prod_comp e (fun i => if x.1 i=0 ∧ x.2 i=0 then (2:ℤ) else -1)]
  apply prod_congr rfl; intro i _
  exact if_congr (local_iff (g i) _ _) rfl rfl

end

end Ternary
#print axioms Ternary.relabel_area
#print axioms Ternary.read_perm
