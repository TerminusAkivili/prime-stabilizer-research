import TernaryPhys

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

def Good (k : Fin r → V n) := Iso k ∧ Function.Injective (lin k)
def Ahead (k : Fin r → V n) (v : V n) :=
  (∀ i,area (k i) v=0) ∧ ¬ ∃ y, v=lin k y

structure Chart (k : Fin r → V n) (u : Fin l → V n) : Prop where
  size : 2*n=2*r+l
  iso : Iso k
  dual : ∃ d : Fin r → V n, ∀ i j, area (k i) (d j)=if i=j then 1 else 0
  perp : ∀ i j, area (k i) (u j)=0
  std : ∀ i j, area (u i) (u j)=↑(J i j)

variable {k : Fin r → V n} {u : Fin l → V n}

theorem andB {a b : Bool} (h : (a && b)=true) : a=true ∧ b=true := by simpa using h

theorem read_chart {f : Frame} (size : 2*n=2*r+l) (h : frameOK n r l f=true) :
    Chart (f.H n r) (f.L n l) := by
  rw [frameOK] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨_,a⟩,b⟩ := h
  refine ⟨size,?_,⟨rows n r f.d,?_⟩,?_,?_⟩
  · intro i j
    have p := (andB (allN_get (andB (allN_get a i.isLt)).1 j.isLt)).1
    simpa only [symp_eq,Nat.cast_zero] using congrArg (Nat.cast (R:=F)) (eq_of_beq p)
  · intro i j
    have p := (andB (allN_get (andB (allN_get a i.isLt)).1 j.isLt)).2
    have z := congrArg (Nat.cast (R:=F)) (eq_of_beq p)
    simpa only [symp_eq,beq_iff_eq,Fin.val_inj,apply_ite (Nat.cast (R:=F)),
      Nat.cast_one,Nat.cast_zero] using z
  · intro i j
    have p := allN_get (andB (allN_get a i.isLt)).2 j.isLt
    simpa only [symp_eq,Nat.cast_zero] using congrArg (Nat.cast (R:=F)) (eq_of_beq p)
  · intro i j
    simpa only [symp_eq] using congrArg (Nat.cast (R:=F))
      (eq_of_beq (allN_get (allN_get b i.isLt) j.isLt))

theorem f3 : (3:F)=0 := by decide

theorem Chart.good (q : Chart k u) : Good k := by
  obtain ⟨D,t⟩ := q.dual
  refine ⟨q.iso,?_⟩
  intro x y e
  funext j
  have z := congrArg (fun v => area v (D j)) e
  simpa [area_lin,t] using z

theorem Chart.test (q : Chart k u) {x : W l} (h : ∀ j, area (lin u x) (u j)=0) :
    x=0 := by
  funext i
  let j : Fin l := ⟨if i.val%2=0 then i.val+1 else i.val-1,by
    have := q.size;split <;> omega⟩
  have other (a : Fin l) (ha : a ≠ i) : J a j=0 := by
    have ne : a.val≠i.val := fun h => ha (Fin.ext h)
    simp only [J,j,beq_iff_eq,bne_iff_ne,Bool.and_eq_true]
    split <;> split_ifs <;> omega
  have nonzero : (J i j : F)≠0 := by
    have p : i.val/2=j.val/2 ∧ i.val≠j.val := by
      dsimp [j]; split <;> omega
    have r : (i.val/2 == j.val/2 && i.val != j.val)=true := by simp [p.1,p.2]
    rw [J,if_pos r]; split <;> decide
  have z := h j
  rw [area_lin,sum_eq_single i] at z
  · rw [q.std] at z
    exact (mul_eq_zero.mp z).resolve_right nonzero
  · intro a _ ha;rw [q.std,other a ha,Nat.cast_zero,mul_zero]
  · simp

theorem Chart.disjoint (q : Chart k u) {x : W l} {y : W r} (h : lin u x=lin k y) :
    x=0 := q.test fun j => by rw [h,area_lin]; simp [q.perp]

theorem Chart.ahead (q : Chart k u) {x : W l} (hx : x≠0) : Ahead k (lin u x) := by
  refine ⟨fun i => by rw [area_lin'];simp [q.perp],?_⟩
  rintro ⟨y,e⟩
  exact hx (q.disjoint e)

def assembly (k : Fin r → V n) (u : Fin l → V n) (D : Fin r → V n) (t : W r × W l × W r) :=
  lin k t.1 + lin u t.2.1 + lin D t.2.2

theorem Chart.full (q : Chart k u) (D : Fin r → V n)
    (d : ∀ i j,area (k i) (D j)=if i=j then 1 else 0) :
    Function.Bijective (assembly k u D) := by
  have get (v : W r × W l × W r) (i : Fin r) :
      area (assembly k u D v) (k i) = -v.2.2 i := by
    simp only [assembly,area_add,area_lin,show ∀ i j,area (k i) (k j)=0 from q.iso,show ∀ j,area (u j) (k i)=0 from
      fun j => by rw [area_flip,q.perp,neg_zero],
      show ∀ j, area (D j) (k i)= -(if i=j then (1:F) else 0) from
        fun j => by rw [area_flip,d]]
    simp
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,?_⟩
  · rintro ⟨x,y,z⟩ ⟨a,b,c⟩ e
    have t : z=c := by
      funext i
      exact neg_injective ((get _ i).symm.trans
        ((congrArg (fun v => area v (k i)) e).trans (get _ i)))
    subst c
    change lin k x + lin u y + lin D z = lin k a + lin u b + lin D z at e
    have f := add_right_cancel e
    have g : lin u (y-b)=lin k (a-x) := by
      rw [map_sub,map_sub,sub_eq_sub_iff_add_eq_add]
      simpa [add_comm] using f
    have s := sub_eq_zero.mp (q.disjoint g)
    subst b
    rw [q.good.2 (add_right_cancel f)]
  · simp only [V,W,F,Fintype.card_prod,Fintype.card_fun,ZMod.card,Fintype.card_fin,← pow_add]
    congr 1
    have := q.size; omega

theorem Chart.exhaust (q : Chart k u) {v : V n} (h : Ahead k v) :
    ∃ (x : W l) (y : W r), x ≠ 0 ∧ v = lin k y + lin u x := by
  obtain ⟨D,t⟩ := q.dual
  obtain ⟨⟨y,x,z⟩,e⟩ := (q.full D t).surjective v
  change lin k y + lin u x + lin D z=v at e
  have hz : z=0 := by
    funext i
    have b := h.1 i
    rw [← e,area_flip,area_add,area_add,area_lin,area_lin,area_lin] at b
    simp [show ∀ i j,area (k i) (k j)=0 from q.iso,show ∀ j,area (u j) (k i)=0 from fun j => by rw [area_flip,q.perp,neg_zero],
      show ∀ j,area (D j) (k i)= -(if i=j then (1:F) else 0) from fun j => by rw [area_flip,t]] at b
    exact b
  rw [hz,map_zero,add_zero] at e
  refine ⟨x,y,fun h0 => h.2 ⟨y,?_⟩,e.symm⟩
  rw [← e,h0,map_zero,add_zero]

end

end Ternary
#print axioms Ternary.read_chart
#print axioms Ternary.Chart.exhaust
