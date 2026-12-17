import TripleForm
open scoped Classical
namespace ThreeSquares
variable {m : ℤ}

variable {T : Type}

theorem least (f : T → ℤ) (b : ∀ x,0<f x) {P : T → Prop} (h : ∃ x,P x) :
    ∃ x,P x ∧ ∀ y,P y → f x≤f y := by
  have e : ∃ n : ℕ,∃ x,P x ∧ (f x).toNat=n := by
    obtain ⟨x,g⟩ := h;exact ⟨_,x,g,rfl⟩
  obtain ⟨x,g,t⟩ := Nat.find_spec e
  refine ⟨x,g,fun y d => ?_⟩
  have l : (f x).toNat≤(f y).toNat := t.symm ▸ Nat.find_min' e ⟨y,d,rfl⟩
  have := b y
  omega

namespace Form

/-- Lexicographic minimization of two leading minors, the other
principal minor through the first coordinate, and the second diagonal. -/
theorem reduce (s : Form m) :
    ∃ q : Form m,q.a≤q.b ∧ -q.a≤2*q.f ∧ 2*q.f≤q.a ∧ q.D≤q.E ∧
      -q.D≤2*q.F ∧ 2*q.F≤q.D := by
  obtain ⟨t,_,a⟩ := least (T:=Form m) Form.a Form.pos (P:=fun _ => True) ⟨s,trivial⟩
  obtain ⟨u,ua,d⟩ := least D dpos (P:=fun q => q.a=t.a) ⟨t,rfl⟩
  obtain ⟨v,⟨va,vd⟩,e⟩ := least E epos (P:=fun q => q.a=t.a ∧ q.D=u.D) ⟨u,ua,rfl⟩
  obtain ⟨q,⟨qa,qd,qe⟩,b⟩ := least Form.b bpos
    (P:=fun q => q.a=t.a ∧ q.D=u.D ∧ q.E=v.E) ⟨v,va,vd,rfl⟩
  have ab : q.a≤q.b := qa.symm ▸ (show t.a≤q.b from a q.swap12 trivial)
  have de : q.D≤q.E := qd.symm ▸ (show u.D≤q.E from d q.swap23 qa)
  have bf (k : ℤ) : q.b≤q.b+2*k*q.f+k^2*q.a :=
    b (q.shear12 k) ⟨qa,(q.shear12_D k).trans qd,qe⟩
  have ef (k : ℤ) : q.E≤q.E+2*k*q.F+k^2*q.D := by
    rw [← q.shear23_E,qe]
    exact e (q.shear23 k) ⟨qa,qd⟩
  have f := bf 1
  have g := bf (-1)
  have h := ef 1
  have i := ef (-1)
  norm_num at f g h i
  exact ⟨q,ab,by linarith,by linarith,de,by linarith,by linarith⟩

theorem bound {a b x r : ℤ} (h : a≤b) (u : -a≤2*x) (v : 2*x≤a)
    (p : 0<a) (e : a*b-x^2=r) : 3*a^2≤4*r := by
  nlinarith [mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr u),mul_le_mul_of_nonneg_left h p.le]

theorem three (s : Form m) : ∃ x y z : ℤ,x^2+y^2+z^2=m := by
  obtain ⟨q,h,f,g,l,u,v⟩ := s.reduce
  have r := bound h f g q.pos (show q.a*q.b-q.f^2=q.D from rfl)
  have t := bound l u v q.dpos q.relation
  have p := q.pos
  have w := q.dpos
  have a : q.a=1 := by
    by_contra e
    have k : 2≤q.a := by omega
    have b : q.a<q.D := by nlinarith
    nlinarith
  have d : q.D=1 := by nlinarith
  have j : q.f=0 := by omega
  have y : q.F=0 := by omega
  have c := q.relation
  have z : q.E=1 := by nlinarith
  unfold D at d
  unfold E at z
  unfold F at y
  have b : q.b=1 := by nlinarith
  have i : q.c=1+q.e^2 := by nlinarith
  have k : q.g=0 := by simpa only [a,j,one_mul,zero_mul,sub_zero] using y
  obtain ⟨x,y,z,m⟩ := q.rep
  rw [a,b,i,j,k] at m
  exact ⟨x+q.e*z,y,z,by linear_combination m⟩

end Form

end ThreeSquares
#print axioms ThreeSquares.Form.reduce
#print axioms ThreeSquares.Form.three
