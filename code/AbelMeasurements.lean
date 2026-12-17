import AbelGates
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

theorem Lift.safe {H : AddSubgroup (Label X)} (l : Lift H) (w : Dual H) : Safe (l.proj w) := by
  intro Y _ _ F hf hn
  let G := along (l.proj w) F
  let S := H.map (left Y)
  let E := H.equivMapOfInjective (left Y) (left_inj X Y)
  have m (u : H) : shift (left Y u.val) G=l.phase w u • G :=
    left_eigen.mpr (fun y => l.eigen w (column F y) u)
  have a : S ≤ modes G := by
    rintro v ⟨u,hu,rfl⟩
    exact eigen_mem hn (m ⟨u,hu⟩)
  obtain ⟨r,_⟩ := lift_of_vec hn a
  obtain ⟨b,hb⟩ := r.partition G hn a
  have ph (u : H) : l.phase w u=r.phase b (E u) := by
    have k := r.eigen b G (E u)
    rw [hb] at k
    exact scalar_unique hn ((m u).symm.trans k)
  have e : G=r.proj b F := by
    funext ⟨x,y⟩
    change l.proj w (column F y) x = _
    rw [l.on_vec,r.on_vec,Pi.smul_apply,Pi.smul_apply,Fintype.card_congr E.toEquiv,
      sum_apply,sum_apply]
    congr 1
    exact Fintype.sum_equiv E.toEquiv _ _ fun u => by
      rw [Pi.smul_apply,Pi.smul_apply,ph]
      exact congrArg ((r.phase b (E u))⁻¹ • ·) (left_apply u F x y).symm
  change Ray G
  change G≠0 at hn
  rw [e] at hn ⊢
  exact r.preserve b F hf hn

omit [Fintype Y] in
theorem clip_safe (s : X →+ Y) (y : Y) : Safe (clip s y) := by
  apply safe_of_matrix
  let B := ((s.comp (AddMonoidHom.snd X X)).prod
    (AddMonoidHom.snd X X - AddMonoidHom.fst X X))
  have k : matrix (clip s y) = fun t => if B t=(y,0) then 1 else 0 := by
    funext ⟨x,z⟩
    by_cases h : s z=y <;> simp [matrix,clip,point,B,sub_eq_zero,h]
  rw [k]
  intro n
  convert ray_fiber B (y,0) ?_ using 1
  · funext x; split <;> simp_all
  by_contra! h
  exact n (funext fun t => if_neg (h t))

theorem clip_total {I J : Type} [Fintype I] [Fintype J] (s : I → J) :
    Balanced (clip s) := by
  intro f g
  unfold bracket
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by
    rw [sum_eq_single (s i)]
    · simp [clip]
    · intro j _ h; simp [clip,Ne.symm h]
    · simp

def Channel.pause {H : AddSubgroup (Label X)} (l : Lift H) :
    Channel X (Dual H) (fun _ => X) := ⟨l.proj,.measure l,l.complete,l.safe⟩

def Channel.mask (s : X →+ Y) : Channel X Y (fun _ => X) :=
  ⟨clip s,.mask s,clip_total s,clip_safe s⟩

end
end AbelPauli
#print axioms AbelPauli.Channel.pause
#print axioms AbelPauli.Channel.mask
