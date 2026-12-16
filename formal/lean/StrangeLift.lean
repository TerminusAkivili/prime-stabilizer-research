/- Lift an ordered three-frequency spectrum to a global phase,
a coordinate permutation and a clock. The argument includes repeated
roots, and the vector being compared need not be a target witness. -/
import StrangeCubic

namespace StrangeLift
open StrangeCubic StrangeFourier StrangePhase Complex
open scoped ComplexConjugate
noncomputable section

theorem nozero {x : ℂ} (h : U x) : x ≠ 0 := by
  unfold U at h
  intro e
  rw [e,zero_mul] at h
  exact zero_ne_one h

theorem cancel {x y a : ℂ} (hx : U x) (e : conj y*x = a) : y = conj a * x := by
  rw [← e,map_mul,starRingEnd_self_apply,mul_assoc,mul_comm (conj x),hx,mul_one]

theorem prod_dif {u : T} (h : Flat u) : p (dif u) = 1 := by
  change conj u.y*u.x*(conj u.z*u.y)*(conj u.x*u.z) = 1
  rw [show conj u.y*u.x*(conj u.z*u.y)*(conj u.x*u.z) =
         (u.x*conj u.x)*(u.y*conj u.y)*(u.z*conj u.z) by ring,h.1,h.2.1,h.2.2]
  norm_num

theorem jump {a b x y c : ℂ} (hx : U x) (ha : U a)
    (e : conj y*x = c*(conj b*a)) {g : ℂ} (base : x = g*a) : y = conj c * g * b := by
  rw [cancel hx e,map_mul,map_mul,starRingEnd_self_apply,base]
  calc
    _ = conj c * g * b * (a*conj a) := by ring
    _ = _ := by rw [ha,mul_one]

theorem factor {a b : T} (ha : Flat a) (hb : Flat b)
    (h : co a = co b) (p₁ : p a = 1) (p₂ : p b = 1) :
    ∃ c : ℂ, c^3 = 1 ∧ b.x = c*a.x ∧ b.y = c*a.y ∧ b.z = c*a.z := by
  simp only [co,Three.mk.injEq] at h
  let c := b.x * conj a.x
  have f : b.x = c * a.x := by
    unfold c
    rw [mul_assoc,mul_comm (conj a.x),ha.1,mul_one]
  have g : b.y = c * a.y := by
    have t : conj b.y*b.x = 1*(conj a.y*a.x) := by
      rw [one_mul,mul_comm (conj b.y),mul_comm (conj a.y),h.2.1]
    simpa using jump hb.1 ha.1 t f
  have k : b.z = c * a.z := by
    have t : conj b.z*b.y = 1*(conj a.z*a.y) := by
      rw [one_mul,mul_comm (conj b.z),mul_comm (conj a.z),h.2.2]
    simpa using jump hb.2.1 ha.2.1 t g
  refine ⟨c,?_,f,g,k⟩
  unfold p at p₁ p₂
  rw [f,g,k] at p₂
  linear_combination p₂ - c^3*p₁

theorem cube_roots (c : ℂ) (h : c^3 = 1) : ∃ j : ℕ, j < 3 ∧ c = ω^j := by
  have f : (c-1)*(c-ω)*(c-conj ω)=0 := by
    rw [bar]
    linear_combination h - (c-1)*quad
  rcases mul_eq_zero.mp f with r|r
  · rcases mul_eq_zero.mp r with r|r
    · exact ⟨0,by decide,by rw [pow_zero,sub_eq_zero.mp r]⟩
    · exact ⟨1,by decide,by rw [pow_one,sub_eq_zero.mp r]⟩
  · exact ⟨2,by decide,by rw [sq_bar,sub_eq_zero.mp r]⟩

def withClock (u : T) (g : ℂ) (j : ℕ) : T :=
  ⟨g*u.x,ω^j*g*u.y,(ω^j)^2*g*u.z⟩

theorem lift_phase {u v : T} (hu : Flat u) (hv : Flat v) (e : roots u = roots v) :
    ∃ (g : ℂ) (j : ℕ), U g ∧ j < 3 ∧ v = withClock u g j := by
  obtain ⟨c,hc,f,k,_⟩ := factor (flat_dif hu) (flat_dif hv) e (prod_dif hu) (prod_dif hv)
  obtain ⟨j,hj,ej⟩ := cube_roots (conj c) (by rw [← map_pow,hc,map_one])
  let g := v.x * conj u.x
  have a : v.x = g*u.x := by
    unfold g
    rw [mul_assoc,mul_comm (conj u.x),hu.1,mul_one]
  have b : v.y = conj c * g * u.y := jump hv.1 hu.1 f a
  have d : v.z = conj c * (conj c * g) * u.z := jump hv.2.1 hu.2.1 k b
  refine ⟨g,j,hv.1.mul hu.1.star,hj,?_⟩
  rw [withClock,← ej]
  cases v
  simp only [Three.mk.injEq]
  exact ⟨a,b,d.trans (by ring)⟩

theorem roots_eq (u : T) : roots u =
    ⟨(conj u.x)^2 * u.y * u.z,(conj u.y)^2 * u.x * u.z,(conj u.z)^2 * u.x * u.y⟩ := by
  simp only [roots,co,dif,map_mul,starRingEnd_self_apply,Three.mk.injEq]
  constructor
  · ring
  · constructor <;> ring

theorem align (u v : T) (hu : Flat u) (h : Same (roots u) (roots v)) :
    ∃ w, Same u w ∧ Flat w ∧ roots w = roots v := by
  rcases h with h|h|h|h|h|h
  · exact ⟨u,.inl rfl,hu,h.symm⟩
  · refine ⟨⟨u.y,u.z,u.x⟩,.inr (.inl rfl),⟨hu.2.1,hu.2.2,hu.1⟩,?_⟩
    rw [h,roots_eq,roots_eq]; simp only [Three.mk.injEq]; refine ⟨?_,?_,?_⟩ <;> first | trivial | ring
  · refine ⟨⟨u.z,u.x,u.y⟩,.inr (.inr (.inl rfl)),⟨hu.2.2,hu.1,hu.2.1⟩,?_⟩
    rw [h,roots_eq,roots_eq]; simp only [Three.mk.injEq]; refine ⟨?_,?_,?_⟩ <;> first | trivial | ring
  · refine ⟨⟨u.x,u.z,u.y⟩,.inr (.inr (.inr (.inl rfl))),⟨hu.1,hu.2.2,hu.2.1⟩,?_⟩
    rw [h,roots_eq,roots_eq]; simp only [Three.mk.injEq]; refine ⟨?_,?_,?_⟩ <;> first | trivial | ring
  · refine ⟨⟨u.z,u.y,u.x⟩,.inr (.inr (.inr (.inr (.inl rfl)))),⟨hu.2.2,hu.2.1,hu.1⟩,?_⟩
    rw [h,roots_eq,roots_eq]; simp only [Three.mk.injEq]; refine ⟨?_,?_,?_⟩ <;> first | trivial | ring
  · refine ⟨⟨u.y,u.x,u.z⟩,.inr (.inr (.inr (.inr (.inr rfl)))),⟨hu.2.1,hu.1,hu.2.2⟩,?_⟩
    rw [h,roots_eq,roots_eq]; simp only [Three.mk.injEq]; refine ⟨?_,?_,?_⟩ <;> first | trivial | ring

theorem ordered {u v : T} (hu : Flat u) (hv : Flat v) (h : spec u = spec v) :
    ∃ (w : T) (g : ℂ) (j : ℕ), Same u w ∧ U g ∧ j < 3 ∧ v = withClock w g j := by
  obtain ⟨w,a,b,c⟩ := align u v hu (cubic hu hv h)
  obtain ⟨g,j,x,y,z⟩ := lift_phase b hv c
  exact ⟨w,g,j,a,x,y,z⟩

#print axioms ordered
end
end StrangeLift
