import AbelUtility
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Postselect
variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) X]

theorem from_prime (h : PauliLine.Ray p f) : Ray f := by
  refine ⟨h.1,?_⟩
  intro u hu
  have m : PauliLine.Joint p f (shift u f) := by
    rw [Weyl.joint_iff]
    intro v c hc t
    let w : Label X := (v.1,ZMod.stdAddChar.compAddMonoidHom v.2.toAddMonoidHom)
    change shift w f=c • f at t
    change shift w (shift u f)=_
    rw [swap,hu w ⟨c,hc,t⟩,one_smul,t,shift_scale]
  obtain ⟨a,e⟩ := h.2 _ m
  exact eigen_mem h.1 e

omit [Fintype Y] in
theorem p_torsion (p : ℕ) [Fact p.Prime] [Module (ZMod p) Y] (x : Y) : p • x=0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p),CharP.cast_eq_zero,zero_smul]

theorem to_prime (h : Ray f) : PauliLine.Ray p f := by
  refine ⟨h.1,fun g t => one_line h.self_dual h.1 le_rfl ?_⟩
  intro u hu a e
  rw [Weyl.joint_iff] at t
  obtain ⟨k,hk⟩ := phase_coord (char_power (p_torsion p) u.2)
  have ne : a ≠ 0 := by
    intro n
    have q := eigen_unit h.1 e;simp [n] at q
  let v : Weyl.Label p X := (u.1,k.toZModLinearMap p)
  have s (g : X → ℂ) : Weyl.shift v g=shift u g := by
    funext x
    exact congrArg (· * g (x+u.1)) (hk x)
  rw [← s];exact t v a ne (by rwa [s])

theorem ray_prime_iff : Ray f ↔ PauliLine.Ray p f := ⟨to_prime,from_prime⟩

def unitsNeeded (p : ℕ) := if p=2 then 6 else RegisterPath.count p

theorem units_pos (p : ℕ) [Fact p.Prime] : 0 < unitsNeeded p := by
  rw [unitsNeeded]
  split
  · decide
  rename_i h;exact Fidelity.count_pos h

/-- A safe universal filter. On every power input that passes, the output
is exactly the cubic ray. -/
structure FilterAt (p : ℕ) [Fact p.Prime] (n : ℕ)
    (A : Op (Fin n → ZMod p) (Triple p)) : Prop where
  safe : Safe A
  exactOn : ∀ v, ∃ c : ℂ, A (copies n v)=c • Planar.cubicUnit p

theorem rescale_cube {v : Triple p → ℂ} {c : ℂ}
    (e : ∀ x,v x=c*cubic x) : ∃ b : ℂ,v=b • Planar.cubicUnit p := by
  refine ⟨c/RegisterPath.normal (Triple p),?_⟩
  rw [Planar.cubicUnit,smul_smul,div_mul_cancel₀ _ (RegisterPath.normal_ne _)]
  exact funext e

theorem odd_filter (odd : p≠2) {v : ZMod p → ℂ} (hn : v ≠0) (nr : ¬Ray v) :
    ∃ A, FilterAt p (unitsNeeded p) A ∧ A (copies (unitsNeeded p) v) ≠0 := by
  rw [unitsNeeded,if_neg odd]
  obtain ⟨_,_,s,t⟩ := extraction (V:=ZMod p) odd
  obtain ⟨w,c,hc,h⟩ := t v hn (fun q => nr (from_prime q))
  have ho : (2:ZMod p)≠0 := by
    intro e
    have d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 _).mp (by simpa using e)
    exact odd (((Nat.dvd_prime Nat.prime_two).mp d).resolve_left (Fact.out:p.Prime).ne_one)
  obtain ⟨K,g,k⟩ := Fidelity.kernels ho w
  have e (f : ZMod p → ℂ) : kernel K (copies (RegisterPath.count p) f)=play w f := k f
  have ne : kernel K (copies (RegisterPath.count p) v)≠0 := by
    rw [e]
    exact fun z => mul_ne_zero hc (dne _ _) ((h 0).symm.trans (congrFun z 0))
  refine ⟨kernel K,⟨?_,?_⟩,ne⟩
  · apply safe_kernel
    apply from_prime (p:=p)
    apply g.to_ray ho
    intro z
    apply ne
    funext y
    simp [kernel,z]
  intro f
  obtain ⟨a,r⟩ := s w f
  rw [e]
  exact rescale_cube r

end
end AbelPauli
#print axioms AbelPauli.ray_prime_iff
#print axioms AbelPauli.odd_filter
