/- The inverse triple-spectrum calculation. We keep the coordinates
unnormalized, so a flat ray is a triple of complex units. No division
or distinctness assumption is used in matching the cubic roots. -/
import StrangeFourier

namespace StrangeCubic
open StrangeFourier StrangePhase Complex
open scoped ComplexConjugate
noncomputable section

structure Three (α : Type) where
  x : α
  y : α
  z : α

def Same {α : Type} (u v : Three α) :=
  v = u ∨ v = ⟨u.y,u.z,u.x⟩ ∨ v = ⟨u.z,u.x,u.y⟩ ∨
  v = ⟨u.x,u.z,u.y⟩ ∨ v = ⟨u.z,u.y,u.x⟩ ∨ v = ⟨u.y,u.x,u.z⟩

abbrev T := Three ℂ
def U (x : ℂ) := x * conj x = 1
def Flat (u : T) := U u.x ∧ U u.y ∧ U u.z
def dif (u : T) : T := ⟨conj u.y*u.x,conj u.z*u.y,conj u.x*u.z⟩
def co (a : T) : T := ⟨a.z*conj a.x,a.x*conj a.y,a.y*conj a.z⟩
def roots (u : T) : T := co (dif u)
def l (u : T) := u.x + u.y + u.z
def b (u : T) := u.x*u.y + u.y*u.z + u.z*u.x
def p (u : T) := u.x*u.y*u.z

def power (a : T) : Three ℝ :=
  ⟨normSq (a.x+a.y+a.z), normSq (a.x+ω*a.y+conj ω*a.z),
   normSq (a.x+conj ω*a.y+ω*a.z)⟩
def spec (u : T) := power (dif u)

theorem one_sum : ω + conj ω + 1 = 0 := by rw [bar]; ring

theorem inverse (a : T) :
    (↑(power a).x : ℂ) + ω*↑(power a).y + conj ω*↑(power a).z = 3*l (co a) := by
  simp only [power,l,co,Complex.normSq_eq_conj_mul_self,map_add,map_mul,starRingEnd_self_apply]
  rw [bar]
  linear_combination (a.y*conj a.x*2 - a.x*conj a.y*2 + a.x*conj a.z*2 -
    a.z*conj a.x*2 - a.y*conj a.z*3 + a.z*conj a.y + a.y*conj a.y + a.z*conj a.z) * quad

theorem recover {u v : T} (h : spec u = spec v) : l (roots u) = l (roots v) := by
  change power (dif u) = power (dif v) at h
  have r := inverse (dif u)
  rw [h,inverse] at r
  exact mul_left_cancel₀ (by norm_num : (3:ℂ) ≠ 0) r.symm

theorem U.mul {x y : ℂ} (hx : U x) (hy : U y) : U (x*y) := by
  unfold U at *
  rw [map_mul]
  linear_combination (y*conj y)*hx + hy

theorem U.star {x : ℂ} (h : U x) : U (conj x) := by
  unfold U at *
  rw [starRingEnd_self_apply,mul_comm,h]

theorem flat_dif {u : T} (h : Flat u) : Flat (dif u) :=
  ⟨h.2.1.star.mul h.1,h.2.2.star.mul h.2.1,h.1.star.mul h.2.2⟩

theorem flat_co {u : T} (h : Flat u) : Flat (co u) :=
  ⟨h.2.2.mul h.1.star,h.1.mul h.2.1.star,h.2.1.mul h.2.2.star⟩

theorem prod_co {u : T} (h : Flat u) : p (co u) = 1 := by
  unfold p co
  change u.z*conj u.x*(u.x*conj u.y)*(u.y*conj u.z) = 1
  rw [show u.z*conj u.x*(u.x*conj u.y)*(u.y*conj u.z) =
         (u.x*conj u.x)*(u.y*conj u.y)*(u.z*conj u.z) by ring,h.1,h.2.1,h.2.2]
  norm_num

theorem middle {u : T} (h : Flat u) (hp : p u = 1) : b u = conj (l u) := by
  unfold Flat U at h
  unfold l b
  rw [map_add,map_add]
  have h₁ : u.x*u.y = conj u.z := by
    unfold p at hp
    linear_combination conj u.z * hp - (u.x*u.y) * h.2.2
  have h₂ : u.y*u.z = conj u.x := by
    unfold p at hp
    linear_combination conj u.x * hp - (u.y*u.z) * h.1
  have h₃ : u.z*u.x = conj u.y := by
    unfold p at hp
    linear_combination conj u.y * hp - (u.z*u.x) * h.2.1
  rw [h₁,h₂,h₃]
  ring

theorem two {a b c d : ℂ} (hs : a+b=c+d) (hp : a*b=c*d) :
    (c=a ∧ d=b) ∨ (c=b ∧ d=a) := by
  have h : (c-a)*(c-b)=0 := by linear_combination hp - c*hs
  rcases mul_eq_zero.mp h with h|h
  · left
    exact ⟨sub_eq_zero.mp h,by linear_combination -hs-h⟩
  · right
    exact ⟨sub_eq_zero.mp h,by linear_combination -hs-h⟩

theorem match_cubic (s t : T) (hl : l s = l t) (hb : b s = b t) (hp : p s = p t) :
    Same s t := by
  rcases s with ⟨a,b',c⟩
  rcases t with ⟨x,y,z⟩
  simp only [l,b,p] at hl hb hp
  have h : (x-a)*(x-b')*(x-c)=0 := by linear_combination -(x^2)*hl + x*hb - hp
  simp only [Same,Three.mk.injEq]
  rcases mul_eq_zero.mp h with h|h
  · rcases mul_eq_zero.mp h with h|h
    · have hx := sub_eq_zero.mp h
      subst x
      have hs : b'+c = y+z := by linear_combination hl
      have ht : b'*c = y*z := by linear_combination hb-a*hl
      rcases two hs ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    · have hx := sub_eq_zero.mp h
      subst x
      have hs : a+c = y+z := by linear_combination hl
      have ht : a*c = y*z := by linear_combination hb-b'*hl
      rcases two hs ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · have hx := sub_eq_zero.mp h
    subst x
    have hs : a+b' = y+z := by linear_combination hl
    have ht : a*b' = y*z := by linear_combination hb-c*hl
    rcases two hs ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem cubic {u v : T} (hu : Flat u) (hv : Flat v) (h : spec u = spec v) :
    Same (roots u) (roots v) := by
  have k := recover h
  have a : p (roots u) = 1 := prod_co (flat_dif hu)
  have c : p (roots v) = 1 := prod_co (flat_dif hv)
  apply match_cubic _ _ k _ (a.trans c.symm)
  rw [middle (u := roots u) (flat_co (flat_dif hu)) a,middle (u := roots v) (flat_co (flat_dif hv)) c]
  exact congrArg _ k

#print axioms cubic
end
end StrangeCubic
