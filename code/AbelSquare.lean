import AbelTriangle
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
    {a b c : ℂ} {r : ℕ}

def Independent (p : ℕ) (u v : Label X) :=
  ∀ w ∈ tors p X, skew u w=1 → skew v w=1 → w=0

omit [Fintype X] [Fact p.Prime] in
theorem Independent.symm (h : Independent p u v) : Independent p v u :=
  fun w hw a b => h w hw b a

omit [Fintype X] [Fact p.Prime] in
theorem Independent.square (h : Independent p u v) (e : p^r • u=0)
    (hu : skew u v ^(p*p)=1) : p • u ∈ tors p X := by
  rw [mem_killed,← mul_smul]
  apply common_zero h (r:=r)
  · rw [smul_comm,e,nsmul_zero]
  · rw [AddChar.map_nsmul_eq_pow,skew_self,one_pow]
  · rw [skew_sym,skew_pow,hu]

omit [Fintype X] [Fact p.Prime] in
theorem Independent.kills (h : Independent p u v) (e : p^r • u=0)
    (g : p^r • v=0) (t : p^r • d=0)
    (off : d∈perp (tors p X)) (hu : skew u v^(p*p)=1) : p • d=0 := by
  have k : skew v u^(p*p)=1 := by rw [← skew_pow,skew_sym,AddChar.map_nsmul_eq_pow,hu]
  apply common_zero h (r:=r)
  · rw [smul_comm,t,nsmul_zero]
  · rw [← skew_transfer]; exact off _ (h.square e hu)
  · rw [← skew_transfer]; exact off _ (h.symm.square g k)

omit [Fintype X] [Fact p.Prime] in
theorem Independent.not_root (h : Independent p u v) (e : p^r • u=0)
    (iso : tors p X ≤ perp (tors p X)) (nz : offset (tors p X) u≠0) :
    skew u v^p≠1 := by
  intro k
  apply nz
  apply (zero_offset _).mpr
  apply iso
  rw [mem_killed]
  apply common_zero h (r:=r)
  · rw [smul_comm,e,nsmul_zero]
  · rw [AddChar.map_nsmul_eq_pow,skew_self,one_pow]
  · rw [skew_sym,skew_pow,k]

theorem tors_axis {X : Type} [AddCommGroup X] [Fintype X]
    (size : Fintype.card X=p*p) (t : ∀ x : X, p • x=0) {x y : X}
    (nx : x≠0) (ny : y≠0) {a b : Dual X} (na : a ≠ 0) (ax : a x=1)
    (ay : a y=1) (bx : b x=1) (by' : b y≠1) : False := by
  let A := AddSubgroup.zmultiples x
  let B := AddSubgroup.zmultiples y
  have di : Disjoint A B := by
    refine prime_disjoint (by rw [axis_size ny (t y)]; exact Fact.out) ?_
    exact fun h => by' (two_chars (a:=b) (b:=0) bx y (AddSubgroup.zmultiples_le.mp h))
  have r := sum_size di
  rw [axis_size nx (t x),axis_size ny (t y)] at r
  have all : (A ⊔ B : AddSubgroup X)=⊤ := by
    apply count_eq le_top
    rw [← Nat.card_eq_fintype_card,AddSubgroup.card_top,Nat.card_eq_fintype_card,size]
    exact r
  apply na
  rw [AddChar.eq_zero_iff]
  intro z
  have m : z ∈ A ⊔ B := by rw [all]; trivial
  obtain ⟨i,hi,j,hj,rfl⟩ := AddSubgroup.mem_sup.mp m
  rw [AddChar.map_add_eq_mul,two_chars (a:=a) (b:=0) ax i hi,two_chars (a:=a) (b:=0) ay j hj]
  simp

theorem choice_corner {H : AddSubgroup (Label X)}
    (l : Lift H) (hf : Critical f) (a : Dual H)
    (u : H) (ne : u≠0) : ∃ b, l.proj b f ≠ 0 ∧ b u≠a u := by
  by_contra! no
  exact ne (Subtype.ext (hf.free _ (l.fixed_of_const a f no)))

theorem square_impossible (hf : Critical f) (size : Fintype.card (tors p X)=p*p)
    (iso : tors p X ≤ perp (tors p X)) : False := by
  let H := tors p X
  have sz : p < Fintype.card H := by
    rw [size]; exact lt_mul_of_one_lt_right (Fact.out : p.Prime).pos (Fact.out : p.Prime).one_lt
  have t : Torsion p H := fun _ h => h
  obtain ⟨l⟩ := has_lift iso
  letI : Nontrivial H := Fintype.one_lt_card_iff_nontrivial.mp
    (lt_trans (Fact.out : p.Prime).one_lt sz)
  obtain ⟨a,ha⟩ := l.branch f hf.nonzero
  obtain ⟨j,hj⟩ := exists_ne (0:H)
  obtain ⟨b,hb,bj⟩ := choice_corner l hf a j hj
  obtain ⟨k,hk,e⟩ := direction t.coe sz b a
  obtain ⟨c,hc,ck⟩ := choice_corner l hf a k hk
  obtain ⟨n,r,hn,hr⟩ := prime_multiplier p (Label X)
  obtain ⟨u,α,pu,ou,eu⟩ := l.edge hf iso t sz ha hb hn hr
  obtain ⟨v,β,pv,ov,ev⟩ := l.edge hf iso t sz ha hc hn hr
  obtain ⟨d,δ,pd,od,ed⟩ := l.edge hf iso t sz hb hc hn hr
  have kn : offset H u≠0 := by
    rw [ou]; exact sub_ne_zero.mpr (fun h => bj (DFunLike.congr_fun h j))
  have ind : Independent p u v := by
    intro w hw aw bw
    by_contra no
    have e1 : offset H u k=1 := by
      rw [ou,AddChar.sub_apply,e,← AddChar.map_add_eq_mul];simp
    have e2 : offset H v k≠1 := by
      rw [ov,AddChar.sub_apply]
      exact fun h => ck (mul_right_cancel₀ (dne a _) (h.trans
        (by rw [← AddChar.map_add_eq_mul]; simp)))
    exact tors_axis size t.coe (x:=⟨w,hw⟩) (fun h => no (congrArg Subtype.val h))
      hk kn aw e1 (b:=offset H v) bw e2
  apply ind.not_root pu iso kn
  refine phase_conflict ha hb hc eu ed ev (le_sup_right.trans (l.labels a f ha))
    (ind.kills pu pv ?_ ?_ (pair_root ha eu ev))
  · rw [smul_sub,smul_add,pd,pu,pv]; simp
  · rw [← zero_offset,map_sub,map_add,od,ou,ov]
    abel

end
end AbelPauli
#print axioms AbelPauli.square_impossible
