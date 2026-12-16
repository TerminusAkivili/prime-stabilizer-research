/- The oriented rank-two type under a simultaneous change of row
basis. No divisions are used. The identities hold over any commutative ring. -/
import Mathlib.Tactic.Ring
namespace StrangeCofactor
variable {K : Type} [CommRing K]
structure Col (K : Type) where
  x : K
  y : K
  z : K
abbrev Rows (K : Type) := Col (Col K)

def dot (u v : Col K) := u.x*v.x+u.y*v.y+u.z*v.z
def cross (u v : Col K) : Col K :=
  ⟨u.y*v.z-u.z*v.y,u.z*v.x-u.x*v.z,u.x*v.y-u.y*v.x⟩
def apply (A : Rows K) (v : Col K) : Col K := ⟨dot A.x v,dot A.y v,dot A.z v⟩
def cof (A : Rows K) : Rows K := ⟨cross A.y A.z,cross A.z A.x,cross A.x A.y⟩
def determinant (A : Rows K) := dot A.x (cross A.y A.z)

theorem oriented (A : Rows K) (u v : Col K) :
    cross (apply A u) (apply A v) = apply (cof A) (cross u v) := by
  simp only [cross,apply,cof,dot,Col.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem pairing (A : Rows K) (u v : Col K) :
    dot (apply A u) (apply (cof A) v) = determinant A * dot u v := by
  simp only [dot,apply,cof,cross,determinant]
  ring

theorem local_SL (x y : Col K) (a b c d : K) (h : a*d-b*c = 1) :
    cross ⟨a*x.x+b*y.x,a*x.y+b*y.y,a*x.z+b*y.z⟩
          ⟨c*x.x+d*y.x,c*x.y+d*y.y,c*x.z+d*y.z⟩ = cross x y := by
  have e (m n u v : K) : (a*m+b*u)*(c*n+d*v)-(a*n+b*v)*(c*m+d*u) = m*v-n*u := by
    calc
      _ = (a*d-b*c)*(m*v-n*u) := by ring
      _ = _ := by rw [h,one_mul]
  simp only [cross,Col.mk.injEq]
  exact ⟨e _ _ _ _,e _ _ _ _,e _ _ _ _⟩

#print axioms oriented
#print axioms pairing
end StrangeCofactor
