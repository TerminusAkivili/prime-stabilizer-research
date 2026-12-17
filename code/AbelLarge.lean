import AbelGrow
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

variable {p : ℕ} [Fact p.Prime]
omit [Fintype X] [Fact p.Prime] in
theorem axis_killed {v : Label X} (e : p • v=0) : Torsion p (AddSubgroup.zmultiples v) :=
  fun _ h => (AddSubgroup.zmultiples_le.mpr (show v ∈ killed p (Label X) from e)) h

theorem Critical.exclude (hf : Critical f) (big : p < Fintype.card (killed p X))
    {B : AddSubgroup (Label X)} (i : B ≤ perp B) (t : Torsion p B)
    (b : p < Fintype.card B) (c : p=2 → p*p < Fintype.card B) : False := by
  have nz : 1 < Fintype.card B := lt_trans (Fact.out : p.Prime).one_lt b
  letI : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp nz
  obtain ⟨u,hu⟩ := exists_ne (0:B)
  have neq : u.val ≠ 0 := fun h => hu (Subtype.ext h)
  let K := AddSubgroup.zmultiples u.val
  have k : K ≤ B := AddSubgroup.zmultiples_le.mpr u.property
  have size : Fintype.card K=p := by
    rw [Fintype.card_zmultiples,addOrderOf_eq_prime (t _ u.property) neq]
  obtain ⟨r⟩ := has_lift (axis_iso u.val)
  obtain ⟨w,hw⟩ := r.branch f hf.nonzero
  have hg := hf.test K (by rw [size]; exact Fact.out) r w hw
  have more := big.trans_le (min_torsion hg.self_dual p)
  have ex : ∃ v ∈ modes (r.proj w f), p • v=0 ∧ v ∉ K := by
    by_contra! no
    have e := inj_size (S:=killed p (modes (r.proj w f))) (T:=K)
      (A:=(modes (r.proj w f)).subtype) Subtype.val_injective
      (fun v hv => no v v.property (congrArg Subtype.val ((mem_killed _ _).mp hv)))
    exact (not_le.mpr more) (e.trans size.le)
  obtain ⟨v,hv,tv,nv⟩ := ex
  have vn : v ≠ 0 := fun h => nv (h ▸ K.zero_mem)
  have hk : K ≤ modes (r.proj w f) := le_sup_right.trans (r.labels w f hw)
  have same : skew u.val v=1 := commuting hw (hk (AddSubgroup.mem_zmultiples _)) hv
  have prime : (Fintype.card (AddSubgroup.zmultiples v)).Prime := by
    rw [Fintype.card_zmultiples,addOrderOf_eq_prime tv vn]
    exact Fact.out
  obtain ⟨L,j,d,kl,vl,sz⟩ := enlarge i (axis_iso v) prime t
    (axis_killed tv) k (compatible_axes same)
  obtain ⟨l⟩ := has_lift j
  exact nv (l.no_extra r kl j (l.full hf j d (b.trans_le sz)
    (fun e => (c e).trans_le sz)) w hw (vl (AddSubgroup.mem_zmultiples v)) hv)

def horizontal (p : ℕ) (X : Type) [AddCommGroup X] : AddSubgroup (Label X) :=
  (killed p X).map (AddMonoidHom.inl X (Dual X))

omit [Fintype X] [Fact p.Prime] in
theorem horizontal_mem {v : Label X} :
    v ∈ horizontal p X ↔ p • v.1=0 ∧ v.2=0 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hx,rfl⟩
  · rintro ⟨h1,h2⟩
    exact ⟨v.1,h1,Prod.ext rfl h2.symm⟩

omit [Fact p.Prime] in
theorem width (p : ℕ) (X : Type) [AddCommGroup X] [Fintype X] :
    Fintype.card (horizontal p X) = Fintype.card (killed p X) := by
  simp only [← Nat.card_eq_fintype_card]
  exact AddSubgroup.card_map_of_injective (H:=Label X)
    (f:=AddMonoidHom.inl X (Dual X)) (fun _ _ h => congrArg Prod.fst h)

omit [Fintype X] [Fact p.Prime] in
theorem horiz_iso (p : ℕ) (X : Type) [AddCommGroup X] :
    horizontal p X ≤ perp (horizontal p X) := by
  intro u hu v hv
  simp [skew_one,(horizontal_mem.mp hu).2,(horizontal_mem.mp hv).2]

omit [Fintype X] [Fact p.Prime] in
theorem horiz_power (p : ℕ) (X : Type) [AddCommGroup X] : Torsion p (horizontal p X) := by
  intro u hu
  exact Prod.ext (horizontal_mem.mp hu).1 (by simp [(horizontal_mem.mp hu).2])

theorem Critical.small (hf : Critical f) (big : p < Fintype.card (killed p X)) :
    p=2 ∧ Fintype.card (killed p X) ≤ p*p := by
  have e := hf.exclude big (horiz_iso p X) (horiz_power p X) (by rwa [width])
  by_contra! no
  exact e (fun h => by rw [width]; exact no h)

end
end AbelPauli
#print axioms AbelPauli.Critical.exclude
#print axioms AbelPauli.Critical.small
