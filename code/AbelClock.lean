import AbelHeight
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

variable {p N : ℕ}

omit [Fintype X] in
theorem symmetric_extend [NeZero N] {v : X} {e : X →+ ZMod N}
    (one : e v=1) {c : Dual X} (t : N • c=0) :
    ∃ B : X →+ Dual X, (∀ x y, B x y=B y x) ∧ B v=c := by
  obtain ⟨k,h⟩ := phase_coord t
  let s (x y : X) := e x*k y + e y*k x - k v*e x*e y
  let B : X →+ Dual X := {
    toFun x := {
      toFun y := ZMod.stdAddChar (s x y)
      map_zero_eq_one' := by simp [s]
      map_add_eq_mul' y z := by
        rw [← AddChar.map_add_eq_mul];congr 1
        simp only [s,map_add]; ring }
    map_zero' := by apply DFunLike.ext; intro y;simp [s]
    map_add' x y := by
      apply DFunLike.ext; intro z
      change ZMod.stdAddChar (s (x+y) z) = ZMod.stdAddChar (s x z)*ZMod.stdAddChar (s y z)
      rw [← AddChar.map_add_eq_mul]; congr 1
      simp only [s,map_add];ring }
  refine ⟨B,?_,?_⟩
  · intro x y
    exact congrArg ZMod.stdAddChar (show s x y=s y x by unfold s;ring)
  apply DFunLike.ext
  intro x
  change ZMod.stdAddChar (s v x)=c x
  rw [show s v x = k x by unfold s;rw [one];ring,h]

theorem turn_axis [Fact p.Prime] (n : ℕ) {v : Label X} (t : p^(n+1) • v=0)
    (h : p^n • v.1 ∉ multiples (p^(n+1)) X) :
    ∃ T : Clifford X (Dual X), (T.lab (p^n • v)).1=0 := by
  obtain ⟨e,he⟩ := axis_coord n h
  obtain ⟨B,s,b⟩ := symmetric_extend he
    (show p^(n+1) • v.2=0 from congrArg Prod.snd t)
  obtain ⟨T,et⟩ := Clifford.bend s
  refine ⟨T.symm.trans (Clifford.fourier X),?_⟩
  have k : T.lab.symm v = (v.1,0) := by
    apply T.lab.injective
    rw [T.lab.apply_symm_apply,et]
    simp [shear,b]
  change (T.lab.symm (p^n • v)).2 = 0
  rw [map_nsmul,k,Prod.smul_snd]
  exact nsmul_zero _

def IsClock (u : Label X) := u.1=0

theorem diagonalize {u : Label X} (hp : (addOrderOf u).Prime) :
    (∃ T : Clifford X (Dual X), IsClock (T.lab u)) ∨
    (∃ T : Clifford X (Dual (Dual X)), IsClock (T.lab u)) := by
  let p := addOrderOf u
  letI : Fact p.Prime := ⟨hp⟩
  have nz : u≠0 := by rintro rfl;rw [addOrderOf_zero] at hp;exact Nat.not_prime_one hp
  have hu : p • u=0 := addOrderOf_nsmul_eq_zero u
  obtain ⟨n,v,e,ne⟩ := prime_depth hp hu nz
  change p^n • v=u at e
  change u ∉ multiples (p^(n+1)) (Label X) at ne
  rw [← e] at ne ⊢
  have t : p^(n+1) • v=0 := by rw [pow_succ',mul_smul,e,hu]
  by_cases k : p^n • v.1 ∉ multiples (p^(n+1)) X
  · exact Or.inl (turn_axis n t k)
  have k' : p^n • v.2 ∉ multiples (p^(n+1)) (Dual X) := by
    intro l
    obtain ⟨x,hx⟩ := (mem_multiples _ _).mp (not_not.mp k)
    obtain ⟨y,hy⟩ := (mem_multiples _ _).mp l
    exact ne ⟨(x,y),Prod.ext hx hy⟩
  let S := Clifford.fourier X
  obtain ⟨T,ht⟩ := turn_axis n (v:=S.lab v)
    (by rw [← map_nsmul,t,map_zero]) k'
  exact .inr ⟨S.trans T,by
    change (T.lab (S.lab (p^n • v))).1=0
    rw [map_nsmul,ht]⟩

end
end AbelPauli
#print axioms AbelPauli.diagonalize
