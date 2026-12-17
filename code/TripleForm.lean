import ThreeSquares
open scoped Classical
namespace ThreeSquares
variable {m : ℤ}

/-- Integral ternary Gram form with leading minors a, ab−f² and 1,
together with an integral representation of m. -/
structure Form (m : ℤ) where
  a : ℤ
  b : ℤ
  c : ℤ
  f : ℤ
  e : ℤ
  g : ℤ
  pos : 0<a
  minor : 0<a*b-f^2
  det : a*b*c+2*f*e*g-a*g^2-b*e^2-c*f^2=1
  rep : ∃ x y z : ℤ,a*x^2+b*y^2+c*z^2+2*f*x*y+2*e*x*z+2*g*y*z=m

namespace Form

variable (q : Form m)
def D := q.a*q.b-q.f^2
def E := q.a*q.c-q.e^2
def F := q.a*q.g-q.f*q.e

theorem dpos : 0<q.D := q.minor

theorem relation : q.D*q.E-q.F^2=q.a := by
  unfold D E F
  linear_combination q.a*q.det

theorem epos : 0<q.E := by
  apply pos_of_mul_pos_right _ q.dpos.le
  have u := q.pos
  have v := q.relation
  nlinarith [sq_nonneg q.F]

theorem bpos : 0<q.b := by
  apply pos_of_mul_pos_right _ q.pos.le
  nlinarith [q.minor,sq_nonneg q.f]

def swap12 : Form m where
  a := q.b
  b := q.a
  c := q.c
  f := q.f
  e := q.g
  g := q.e
  pos := q.bpos
  minor := by rw [mul_comm];exact q.minor
  det := by linear_combination q.det
  rep := by
    obtain ⟨x,y,z,h⟩ := q.rep
    exact ⟨y,x,z,by linear_combination h⟩

def swap23 : Form m where
  a := q.a
  b := q.c
  c := q.b
  f := q.e
  e := q.f
  g := q.g
  pos := q.pos
  minor := q.epos
  det := by linear_combination q.det
  rep := by
    obtain ⟨x,y,z,h⟩ := q.rep
    exact ⟨x,z,y,by linear_combination h⟩

/-- Add k times the first basis vector to the second. -/
def shear12 (k : ℤ) : Form m where
  a := q.a
  b := q.b+2*k*q.f+k^2*q.a
  c := q.c
  f := q.f+k*q.a
  e := q.e
  g := q.g+k*q.e
  pos := q.pos
  minor := by convert q.minor using 1;ring
  det := by linear_combination q.det
  rep := by
    obtain ⟨x,y,z,h⟩ := q.rep
    exact ⟨x-k*y,y,z,by linear_combination h⟩

/-- Add k times the second basis vector to the third. -/
def shear23 (k : ℤ) : Form m where
  a := q.a
  b := q.b
  c := q.c+2*k*q.g+k^2*q.b
  f := q.f
  e := q.e+k*q.f
  g := q.g+k*q.b
  pos := q.pos
  minor := q.minor
  det := by linear_combination q.det
  rep := by
    obtain ⟨x,y,z,h⟩ := q.rep
    exact ⟨x,y-k*z,z,by linear_combination h⟩

theorem shear12_D (k : ℤ) : (q.shear12 k).D=q.D := by simp only [D,shear12];ring
theorem shear23_E (k : ℤ) : (q.shear23 k).E=q.E+2*k*q.F+k^2*q.D := by
  simp only [D,E,F,shear23];ring

end Form

end ThreeSquares
#print axioms ThreeSquares.Form.relation
#print axioms ThreeSquares.Form.shear12
#print axioms ThreeSquares.Form.shear23
