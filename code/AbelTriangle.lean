import AbelEdge
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

variable {p : ℕ} [Fact p.Prime] {u v d : Label X} {x y z : X → ℂ}
    {a b c : ℂ}

omit [Fintype X] [AddCommGroup X] in
theorem circuit {U V D E : Module.End ℂ (X → ℂ)} {q r t : ℂ}
    (hy : y≠0) (hz : z≠0)
    (e : Edge p x y U a) (m : Edge p y z D b) (s : Edge p x z V c)
    (h : U*D=q • (D*U)) (hq : q^(p*p)=1)
    (l : D*U=V*E) (g : E x=t • x) (f : E*V=r • (V*E)) (hr : r^p=1) :
    q^p=1 := by
  have k := DFunLike.congr_fun l x
  rw [Module.End.mul_apply,e.2.1,map_smul,m.2.1,Module.End.mul_apply,g,map_smul,s.2.1,
    smul_smul,smul_smul] at k
  have ab := scalar_unique hz k
  have w : r^((2*p).choose 2)=1 := by
    rw [Nat.choose_two_right,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<2),
      pow_mul,hr,one_pow]
  have pow : ((D*U)^(2*p)) x = (a*b)^(2*p) • x := by
    rw [l,braid_pow f,w,one_smul,Module.End.mul_apply,pow_on g,map_smul,s.twice,
      smul_smul,ab,mul_pow]
  exact twice_phase (Fact.out : p.Prime).pos hq
    (triangle_phase hy e.1 m.1 h e.2.1 e.twice m.twice pow)

theorem correcting {k : Label X} (e : k=d+u-v) :
    ∃ t : ℂ, op d * op u = op v * (t • op k) := by
  refine ⟨u.2 d.1 / k.2 v.1,?_⟩
  rw [op_add,mul_smul_comm,op_add,smul_smul,div_mul_cancel₀ _ (dne _ _),
    show v+k=d+u by rw [e]; abel]

omit [Fact p.Prime] in
theorem pair_root (hx : x≠0) (e : Edge p x y (op u) a) (s : Edge p x z (op v) c) :
    skew u v ^ (p*p)=1 := by
  have h := commuting hx (e.power hx) (s.power hx)
  rwa [skew_pow,AddChar.map_nsmul_eq_pow,← pow_mul] at h

theorem phase_conflict (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (e : Edge p x y (op u) a) (m : Edge p y z (op d) b) (s : Edge p x z (op v) c)
    (eig : tors p X ≤ modes x) (killed : p • (d+u-v)=0) : skew u v ^ p=1 := by
  let k := d+u-v
  obtain ⟨t,h⟩ := correcting (k:=k) (d:=d) (u:=u) (v:=v) rfl
  obtain ⟨a',_,ha'⟩ := eig (show k ∈ tors p X from killed)
  have f : (t • op k)*op v=skew k v • (op v*(t • op k)) := by
    rw [smul_mul_assoc,op_swap,mul_smul_comm,smul_comm]
  have g : (t • op k) x=(t*a') • x := by
    rw [LinearMap.smul_apply,mul_smul];exact congrArg _ ha'
  have r : skew k v^p=1 := by rw [← skew_pow,show p • k=0 from killed,skew_zero]
  have su : skew u d ^ p=skew u v ^ p := by
    rw [← AddChar.map_nsmul_eq_pow,← AddChar.map_nsmul_eq_pow]
    have ek : p • d=p • v-p • u := by
      rw [smul_sub,smul_add,sub_eq_zero] at killed
      exact eq_sub_of_add_eq killed
    rw [ek,sub_eq_add_neg,AddChar.map_add_eq_mul] 
    simp [AddChar.map_neg_eq_conj,AddChar.map_nsmul_eq_pow]
  have hq : skew u d^(p*p)=1 := by
    rw [pow_mul,su,← pow_mul]; exact pair_root hx e s
  exact su.symm.trans (circuit hy hz e m s (op_swap u d) hq h g f r)

end
end AbelPauli
#print axioms AbelPauli.phase_conflict
