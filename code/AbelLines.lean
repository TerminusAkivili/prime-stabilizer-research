import AbelSection
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

variable {p : ℕ} [Fact p.Prime] {H : AddSubgroup (Label X)}
def Torsion (p : ℕ) (H : AddSubgroup (Label X)) := ∀ u ∈ H, p • u = 0

/-- If every prime-order outcome is zero or a stabilizer. -/
def Terminal (f : X → ℂ) := ∀ (K : AddSubgroup (Label X)), (Fintype.card K).Prime →
    ∀ (l : Lift K) (w : Dual K), l.proj w f ≠ 0 → Ray (l.proj w f)

omit [Fintype X] in
theorem colliding (a : Dual X) (h : ∀ x : X, p • x = 0) :
    ∃ k : X → ZMod p, ∀ x y, k x=k y → a (x-y)=1 := by
  have e (x : X) : a x ^ p = 1 := by rw [← AddChar.map_nsmul_eq_pow,h];simp
  choose k hk using fun x => root_index (e x)
  refine ⟨k,fun x y he => ?_⟩
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul,← hk,he,hk,mul_comm,back]

theorem direction (h : ∀ x : X, p • x=0) (hb : p < Fintype.card X)
    (a b : Dual X) : ∃ x : X, x≠0 ∧ a x=b x := by
  obtain ⟨k,hk⟩ := colliding (a-b) h
  obtain ⟨x,y,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt k (by rwa [ZMod.card])
  have t := hk x y e
  rw [AddChar.sub_apply] at t
  exact ⟨x-y,sub_ne_zero.mpr ne,mul_right_cancel₀ (dne b _)
    (t.trans (by rw [← AddChar.map_add_eq_mul]; simp))⟩

theorem direction_pair (h : ∀ x : X, p • x=0) (hb : p*p < Fintype.card X)
    (a b c : Dual X) : ∃ x : X, x≠0 ∧ a x=b x ∧ c x=b x := by
  obtain ⟨k,hk⟩ := colliding (a-b) h
  obtain ⟨m,hm⟩ := colliding (c-b) h
  obtain ⟨x,y,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x => (k x,m x))
    (by rwa [Fintype.card_prod,ZMod.card])
  have t := hk x y (congrArg Prod.fst e)
  have s := hm x y (congrArg Prod.snd e)
  rw [AddChar.sub_apply] at t s
  exact ⟨x-y,sub_ne_zero.mpr ne,mul_right_cancel₀ (dne b _)
    (t.trans (by rw [← AddChar.map_add_eq_mul]; simp)),mul_right_cancel₀ (dne b _)
    (s.trans (by rw [← AddChar.map_add_eq_mul]; simp))⟩

omit [Fintype X] [Fact p.Prime] in
theorem Torsion.coe (t : Torsion p H) (u : H) : p • u = 0 :=
  Subtype.ext (t _ u.property)

omit [Fintype X] [Fact p.Prime] in
theorem Torsion.dual (t : Torsion p H) (w : Dual H) : p • w = 0 := by
  ext x : 1
  rw [AddChar.nsmul_apply,← AddChar.map_nsmul_eq_pow,t.coe,AddChar.map_zero_eq_one]
  rfl

namespace Lift
variable (l : Lift H) (hf : Terminal f) (iso : H ≤ perp H) (t : Torsion p H)
include hf iso t

theorem on_section {a b c : Dual H} (ha : l.proj a f ≠ 0)
    (hb : l.proj b f ≠ 0) (hc : l.proj c f ≠ 0)
    {u : H} (hu : u ≠ 0) (ab : a u=b u) (cb : c u=b u) :
    l.proj (a-b+c) f ≠ 0 := by
  let g := l.line b u f
  have ea : l.proj a g ≠ 0 := by simpa [g,l.line_proj _ _ iso,ab] using ha
  have eb : l.proj b g ≠ 0 := by simpa [g,l.line_proj _ _ iso] using hb
  have ec : l.proj c g ≠ 0 := by simpa [g,l.line_proj _ _ iso,cb] using hc
  have pr : (Fintype.card (AddSubgroup.zmultiples u.val)).Prime := by
    rw [Fintype.card_zmultiples,addOrderOf_eq_prime (t _ u.property)
      (show u.val ≠ 0 from fun e => hu (Subtype.ext e))]
    exact Fact.out
  have ng : g≠0 := fun e => eb (by rw [e,map_zero])
  have he : Ray g := hf _ pr _ _ ng
  have h := l.affine g he ea eb ec
  rw [show g=l.line b u f by rfl,l.line_proj _ _ iso] at h
  split at h <;> [exact h; exact False.elim (h rfl)]

theorem segment (size : p < Fintype.card H)
    {a b : Dual H} (ha : l.proj a f ≠ 0) (hb : l.proj b f ≠ 0) (n : ℕ) :
    l.proj (n • (a-b) + b) f ≠ 0 := by
  obtain ⟨u,hu,e⟩ := direction t.coe size a b
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [succ_nsmul,show n • (a-b)+(a-b)+b = a-b+(n • (a-b)+b) by abel]
    apply l.on_section hf iso t ha hb ih hu e
    have eq : (a-b) u=1 := by rw [AddChar.sub_apply,e,← AddChar.map_add_eq_mul]; simp
    simp [eq]

theorem three (size : p < Fintype.card H) (more : p=2 → p*p < Fintype.card H)
    {a b c : Dual H} (ha : l.proj a f ≠ 0) (hb : l.proj b f ≠ 0) (hc : l.proj c f ≠ 0) :
    l.proj (a-b+c) f ≠ 0 := by
  by_cases h : p=2
  · obtain ⟨u,hu,h1,h2⟩ := direction_pair t.coe (more h) a b c
    exact l.on_section hf iso t ha hb hc hu h1 h2
  obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two h
  let m := (k+1) • (a-c) + c
  have hm : l.proj m f ≠ 0 := l.segment hf iso t size ha hc _
  have r := l.segment hf iso t size hm hb 2
  have e : (2:ℕ) • m = a+c := by
    unfold m
    rw [smul_add,smul_smul,show 2*(k+1)=p+1 by omega,succ_nsmul,t.dual,zero_add,two_smul]
    abel
  rwa [smul_sub,e,two_smul,show a+c-(b+b)+b=a-b+c by abel] at r
end Lift
end
end AbelPauli
#print axioms AbelPauli.Lift.three
