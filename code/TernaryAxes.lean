import TernaryOrder

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

def Axes (k : Fin r → V n) (x z : V n) :=
  (∀ i,area (k i) x=0) ∧ (∀ i,area (k i) z=0) ∧ area x z=1

theorem area_add' (x y z : V n) : area x (y+z) = area x y+area x z := by
  rw [area_flip,area_add,neg_add,← area_flip,← area_flip]

theorem area_scale' (a : F) (x y : V n) : area x (a • y)=a*area x y := by
  rw [area_flip,area_scale,area_flip x y,mul_neg,neg_neg]

def massIndex (k : Fin r → V n) (s : W r) := ⌊(wave k s 0).re⌋
def spec (k : Fin r → V n) (s : W r) (v : V n) := ⌊power k s v⌋
def test (k : Fin r → V n) (s : W r) (x z : V n) :=
  measure (spec k s) (massIndex k s) x z

variable {k h : Fin r → V n} {u : Fin 2 → V n} {x z : V n}

theorem Axes.left (a : Axes k x z) : Ahead k x := by
  refine ⟨a.1,?_⟩
  rintro ⟨y,t⟩
  have b := a.2.2
  rw [t,area_lin] at b
  simp [a.2.1] at b

theorem Axes.right (a : Axes k x z) : Ahead k z := by
  refine ⟨a.2.1,?_⟩
  rintro ⟨y,t⟩
  have b := a.2.2
  rw [t,area_flip,area_lin] at b
  simp [a.1] at b

theorem Chart.axes (q : Chart k u) : Axes k (u 0) (u 1) :=
  ⟨fun i => q.perp i _,fun i => q.perp i _,by rw [q.std];decide⟩

theorem test_shift (k : Fin r → V n) (s : W r) (v w : V n) (a b : W r) :
    test k s (lin k a+v) (lin k b+w)=test k s v w := by
  have t : lin k a + v + (lin k b + w) = lin k (a+b) + (v+w) := by rw [map_add]; abel
  have z : lin k a + v + (2 • (lin k b + w)) = lin k (a+2 • b)+(v+2 • w) := by
    simp only [two_smul,map_add];abel
  simp only [test,measure,spec,t,z,power_shift]

theorem area_orth {x y : V n} (p : Iso k) (a : ∀ i,area (k i) x=0)
    (b : ∀ i,area (k i) y=0) (u v : W r) :
    area (lin k u+x) (lin k v+y)=area x y := by
  have p' : ∀ i j,area (k i) (k j)=0 := p
  have t := area_flip (lin k v) x
  rw [area_add,area_add',area_add',t,area_lin,area_lin,area_lin]
  simp [area_lin',p',a,b]

theorem oriented_area (v w : V n) (h : area v w=1) (a b c d : F) :
    area (a • v+b • w) (c • v+d • w)=a*d-b*c := by
  have t := area_flip v w
  simp only [area_add,area_add',area_scale,area_scale',area_zero,t,h]
  ring

theorem Chart.compare (q : Chart k u) (a : Axes k x z) (s : W r) :
    Ternary.test k s x z=Ternary.test k s (u 0) (u 1) := by
  obtain ⟨p,i,_,e⟩ := q.exhaust a.left
  obtain ⟨b,j,_,f⟩ := q.exhaust a.right
  have m (y : W 2) (w : Fin r) : area (k w) (lin u y)=0 := by rw [area_lin'];simp [q.perp]
  have d := a.2.2
  rw [e,f,area_orth q.iso (m _) (m _)] at d
  have l (t : W 2) : lin u t=t 0 • u 0+t 1 • u 1 := by rw [lin_apply,Fin.sum_univ_two]
  rw [l,l,oriented_area _ _ q.axes.2.2] at d
  rw [e,f,test_shift,l,l]
  exact oriented (spec k s) (massIndex k s) (by simp [spec]) _ _ _ _ _ _ d

theorem Axes.move {s t : W r} {P : Action n} (a : Axes k x z) (e : Rel P k h s t)
    (g : Good k) : Axes h (P.op x) (P.op z) :=
  ⟨(e.ahead g a.left).1,(e.ahead g a.right).1,by rw [P.pair,a.2.2]⟩

theorem test_move {s t : W r} {P : Action n} (g : Good k) (a : Rel P k h s t) (x z : V n) :
    test k s x z=test h t (P.op x) (P.op z) := by
  have eq (v : V n) : spec k s v=spec h t (P.op v) := by
    simp only [spec,power,wave_rel g a]
  have m : massIndex k s=massIndex h t := by simp only [massIndex,wave_rel g a,map_zero]
  simp only [test,measure,eq,m,map_add,map_nsmul]

end

end Ternary
#print axioms Ternary.Chart.compare
#print axioms Ternary.test_move
