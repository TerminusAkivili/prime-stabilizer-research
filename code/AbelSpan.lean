import AbelLines
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

/-- A hypothetical irreducible input in the one-copy argument. -/
structure Critical (f : X → ℂ) : Prop where
  nonzero : f ≠ 0
  test : Terminal f
  free : ∀ u ∈ modes f, u=0

variable {p : ℕ} [Fact p.Prime] {H K : AddSubgroup (Label X)}
namespace Lift
variable (l : Lift H)

theorem full (hf : Critical f) (iso : H ≤ perp H) (t : Torsion p H)
    (size : p < Fintype.card H) (more : p=2 → p*p < Fintype.card H) (a : Dual H) :
    l.proj a f ≠ 0 := by
  obtain ⟨w,hw⟩ := l.branch f hf.nonzero
  let M : AddSubgroup (Dual H) := {
    carrier := {x | l.proj (x+w) f ≠ 0}
    zero_mem' := by simpa
    add_mem' := fun {x y} hx hy => by
      change l.proj (x+y+w) f ≠ 0
      rw [show x+y+w=x+w-w+(y+w) by abel]
      exact l.three hf.test iso t size more (a:=x+w) (c:=y+w) hx hw hy
    neg_mem' := fun {x} hx => by
      change l.proj (-x+w) f ≠ 0
      rw [show -x+w=w-(x+w)+w by abel]
      exact l.three hf.test iso t size more (b:=x+w) hw hx hw }
  have m : a - w ∈ M := by
    by_contra no
    obtain ⟨u,hu,e⟩ := annihilate M ⟨_,no⟩
    refine hu (Subtype.ext (hf.free u.val (l.fixed_of_const w f ?_)))
    intro z hz
    have h := e (z-w) (show z-w ∈ M from by change l.proj _ f ≠ 0; simpa)
    rw [AddChar.sub_apply] at h
    exact mul_right_cancel₀ (dne w _) (h.trans (by rw [← AddChar.map_add_eq_mul]; simp))
  change l.proj (a-w+w) f ≠ 0 at m
  simpa using m

theorem compatible {v : H} {g : X → ℂ} {c : ℂ} (iso : H ≤ perp H)
    (a : Dual H) (hn : l.proj a g ≠ 0) (e : shift v g = c • g) :
    l.phase a v = c := by
  apply scalar_unique hn
  rw [← l.eigen,← l.commutes _ _ (iso v.property),e,map_smul]

theorem eig_commutes (r : Lift K) (e : K ≤ H) (iso : H ≤ perp H)
    (a : Dual H) (b : Dual K) (f : X → ℂ) :
    l.proj a (r.proj b f) = r.proj b (l.proj a f) := by
  rw [r.on_vec,map_smul,map_sum,r.on_vec]
  congr 1
  exact sum_congr rfl (fun v _ => by rw [map_smul,l.commutes _ _ (iso (e v.property))])

theorem force {v : H} {a b : Dual H} (e : l.phase a v = l.phase b v) :
    a v = b v :=
  (mul_left_cancel₀ (l.c_ne v) ((div_eq_div_iff (dne a v) (dne b v)).mp e)).symm

theorem no_extra (r : Lift K) (e : K ≤ H) (iso : H ≤ perp H)
    (all : ∀ a : Dual H, l.proj a f ≠ 0)
    (b : Dual K) (hn : r.proj b f ≠ 0) {v : Label X} (hv : v ∈ H)
    (h : v ∈ modes (r.proj b f)) : v ∈ K := by
  by_contra no
  obtain ⟨c,ne,tr⟩ := separate (K.comap H.subtype)
    (x:=⟨v,hv⟩) (show (⟨v,hv⟩:H) ∉ K.comap H.subtype from no)
  obtain ⟨a,ha⟩ := l.branch _ hn
  have p (u : K) : l.phase a (AddSubgroup.inclusion e u) = r.phase b u :=
    l.compatible iso a ha (r.eigen b f u)
  have hh : l.proj (a+c) (r.proj b f) ≠ 0 := by
    rw [l.eig_commutes r e iso]
    have fix : r.proj b (l.proj (a+c) f) = l.proj (a+c) f := by
      apply r.fixes
      intro u
      rw [← p]
      have tz : c (AddSubgroup.inclusion e u) = 1 := tr _ u.property
      have q := l.eigen (a+c) f (AddSubgroup.inclusion e u)
      simpa [phase,tz] using q
    rw [fix]
    exact all _
  obtain ⟨d,_,t⟩ := h
  let V : H := ⟨v,hv⟩
  have h1 := l.compatible (v:=V) iso a ha t
  have h2 := l.compatible (v:=V) iso (a+c) hh t
  have hv' := l.force (h2.trans h1.symm)
  rw [AddChar.add_apply] at hv'
  exact ne (mul_left_cancel₀ (dne a V) (hv'.trans (mul_one _).symm))
end Lift
end
end AbelPauli
#print axioms AbelPauli.Lift.full
#print axioms AbelPauli.Lift.no_extra
