import PrimeSend
open Finset RankTransfer RegisterPath Postselect AbelPauli
open scoped Classical
namespace PrimeCircuit
noncomputable section
variable {p n m : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module (ZMod p) X] [Module (ZMod p) Y] [Module (ZMod p) Z]

section
omit [Module (ZMod p) X] [Module (ZMod p) Y] [Fact p.Prime]
variable {T : Op X Y}

omit [Fintype X] in
theorem rigid {u : Label X} {c : ℂ} (h : ∀ f, shift u f = c • f) : u=0 := by
  have e : 1=c := by simpa [shift] using congrFun (h (fun _ => 1)) 0
  subst c
  have s : u.1 = 0 := by
    by_contra k
    have q := congrFun (h (point 0)) 0
    simp [shift,point,k] at q
  exact Prod.ext s (AddChar.eq_zero_iff.mpr fun x => by
    simpa [shift] using congrFun (h (fun _ => 1)) x)

theorem free_out (surj : Function.Surjective T) (v : Label Y) (h : v ∈ locks T) : v=0 := by
  obtain ⟨c,_,hc⟩ := link_iff.mp (lock_iff.mp h)
  apply rigid (c:=c)
  intro f
  obtain ⟨g,rfl⟩ := surj f
  rw [hc,shift_zero]

theorem free_in (inj : Function.Injective T) (u : Label X) (h : u ∈ checks T) : u=0 := by
  obtain ⟨c,hc,e⟩ := link_iff.mp (check_iff.mp h)
  apply rigid (c:=c⁻¹)
  intro f
  apply inj
  rw [map_smul,← shift_zero (T f),e,inv_smul_smul₀ hc]

/-- For a unitary Choi ray the relation on Pauli labels is the graph
of an additive equivalence. This supplies an actual Clifford gate. -/
theorem clifford_of_live (l : Live T)
    (h : ∀ f g,bracket (T f) (T g)=bracket f g) (card : Fintype.card X=Fintype.card Y) :
    ∃ C : Clifford X Y, C.map.toLinearMap=T := by
  let r := unitaryEquiv T h card
  have inj : Function.Injective T := r.injective
  have surj : Function.Surjective T := r.surjective
  have a (u : Label X) : ∃ v,links T u v := by
    apply l.from
    intro w hw
    rw [free_in inj w hw,skew_zero]
  have b (v : Label Y) : ∃ u,links T u v := by
    apply l.to
    intro w hw
    rw [free_out surj w hw,skew_zero]
  have uniq {u : Label X} {v w : Label Y} (i : links T u v) (j : links T u w) : v=w := by
    apply sub_eq_zero.mp
    apply free_out surj
    rw [lock_iff]
    simpa using i.sub j
  have uniq' {u w : Label X} {v : Label Y} (i : links T u v) (j : links T w v) : u=w := by
    apply sub_eq_zero.mp
    apply free_in inj
    rw [check_iff]
    simpa using i.sub j
  choose L hL using a
  choose M hM using b
  let lab : Label X ≃+ Label Y := {
    toFun := L
    invFun := M
    left_inv u := uniq' (hM _) (hL u)
    right_inv v := uniq (hL _) (hM v)
    map_add' u v := uniq (hL _) ((hL u).add (hL v)) }
  exact ⟨⟨r,lab,h,fun u => link_iff.mp (hL u)⟩,rfl⟩
end

theorem gaussian_turn (odd : (2:F) ≠ 0) {K : X × Y → ℂ} (a : Gauss.Form p K)
    (h : ∀ f g,bracket (kernel K f) (kernel K g)=bracket f g)
    (card : Fintype.card X = Fintype.card Y) :
    Schedule p (fun _ : Unit => kernel K) := by
  have n : kernel K ≠ 0 := by
    intro z
    have t := (unitaryEquiv _ h card).injective
    have v : kernel K (point 0) = kernel K 0 := by rw [z];rfl
    exact (ray_point _).1 (t v)
  obtain ⟨C,e⟩ := clifford_of_live (live_kernel odd a n) h card
  rw [← e]
  exact Schedule.turn C

end
end PrimeCircuit
#print axioms PrimeCircuit.clifford_of_live
#print axioms PrimeCircuit.gaussian_turn
