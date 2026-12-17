import TriPeel
open Finset Real
open scoped Classical
namespace Planar.Codes
noncomputable section
variable {R V A B C : Type} [Field R]
  [AddCommGroup V] [Module R V] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  (a : V →ₗ[R] A) (b : V →ₗ[R] B) (c : V →ₗ[R] C)

def Stuck := ∀ v, v ∈ active a v ⊔ active b v ⊔ active c v

namespace Stuck
variable {a b c}

theorem rotate (hs : Stuck a b c) : Stuck b c a := by
  intro v
  rw [sup_comm _ (active a v),← sup_assoc]
  exact hs _

theorem isolated (hs : Stuck a b c) (v : V) (ha : a v=0) (hb : b v=0) : v=0 := by
  have h := hs v
  simp only [active,ha,hb,if_true,bot_sup_eq] at h
  by_cases hc : c v=0
  · simpa [hc] using h
  · rw [if_neg hc,LinearMap.mem_ker] at h
    exact (hc h).elim

theorem pair (hs : Stuck a b c) (v : V) : v ∈ LinearMap.ker a ⊔ LinearMap.ker b := by
  have bound {X : Type} [AddCommGroup X] [Module R X] (f : V →ₗ[R] X) (w : V) :
      active f w ≤ LinearMap.ker f := by unfold active; split <;> simp
  have hc : LinearMap.ker c ≤ LinearMap.ker a ⊔ LinearMap.ker b := by
    intro w hw
    have t := hs w
    rw [show active c w = ⊥ by simp [active,LinearMap.mem_ker.mp hw],sup_bot_eq] at t
    exact (sup_le_sup (bound a w) (bound b w)) t
  exact (sup_le (sup_le_sup (bound a v) (bound b v)) ((bound c v).trans hc)) (hs v)

def iso (hs : Stuck a b c) :
    V ≃ₗ[R] (LinearMap.range a × LinearMap.range b) := by
  refine LinearEquiv.ofBijective (a.rangeRestrict.prod b.rangeRestrict) ⟨?_,?_⟩
  · intro x y h
    have ea : a x = a y := congrArg (fun z => z.1.val) h
    have eb : b x = b y := congrArg (fun z => z.2.val) h
    exact sub_eq_zero.mp (hs.isolated (x-y) (by rw [map_sub,ea,sub_self])
      (by rw [map_sub,eb,sub_self]))
  · rintro ⟨⟨_,⟨x,rfl⟩⟩,⟨_,⟨y,rfl⟩⟩⟩
    obtain ⟨w,hw,z,hz,e⟩ := Submodule.mem_sup.mp (hs.pair (x-y))
    have eq : x-w=y+z := by
      rw [show z=x-y-w by rw [← e,add_sub_cancel_left]]
      abel
    refine ⟨x-w,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change a (x-w)=a x
      rw [map_sub,LinearMap.mem_ker.mp hw,sub_zero]
    · change b (x-w)=b y
      rw [eq,map_add,LinearMap.mem_ker.mp hz,add_zero]

theorem dim_pair [Finite A] [Finite B] (hs : Stuck a b c) :
    size V = foot a + foot b := by
  unfold foot
  rw [← size_prod]
  exact congrArg (fun m : ℕ => log m) (Nat.card_congr hs.iso.toEquiv)

theorem equal_foot [Finite A] [Finite B] [Finite C] (hs : Stuck a b c) :
    foot a = foot c ∧ foot b = foot c := by
  have h1 := hs.dim_pair
  have h2 := hs.rotate.dim_pair
  have h3 := hs.rotate.rotate.dim_pair
  constructor <;> linarith

end Stuck
end
end Planar.Codes
#print axioms Planar.Codes.Stuck.equal_foot
