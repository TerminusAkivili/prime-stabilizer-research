import AbelMass
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

theorem dne (l : Dual X) (x : X) : l x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [AddChar.norm_apply]; exact one_ne_zero)

omit [Fintype X] in
theorem back (l : Dual X) (x : X) : l (-x) * l x = 1 := by
  rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

/-- Restriction of a character to a subgroup is onto on duals. -/
theorem extend {H : AddSubgroup X} (c : Dual H) :
    ∃ l : Dual X, ∀ x : H, l x = c x := by
  by_contra! h
  let g (l : Dual X) := l.compAddMonoidHom H.subtype - c
  have nz (l : Dual X) : g l ≠ 0 := by
    obtain ⟨x,hx⟩ := h l
    exact sub_ne_zero.mpr (fun e => hx (DFunLike.congr_fun e x))
  have t : ∑ l : Dual X, ∑ x, g l x = 0 := sum_eq_zero (fun l _ => by
    rw [AddChar.sum_eq_ite,if_neg (nz l)])
  rw [sum_comm] at t
  have e (x : H) : ∑ l : Dual X, g l x = if x=0 then (Fintype.card X:ℂ) else 0 := by
    simp only [g,AddChar.sub_apply,AddChar.compAddMonoidHom_apply,AddSubgroup.subtype_apply,
      ← sum_mul,AddChar.sum_apply_eq_ite]
    by_cases hx : x=0 <;> simp [hx]
  simp [e,Fintype.card_ne_zero] at t

def skew (u : Label X) : Dual (Label X) where
  toFun v := v.2 u.1 * u.2 (-v.1)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp [AddChar.map_add_eq_mul]; ring

omit [Fintype X] in
theorem skew_swap (u v : Label X) : skew u v = skew v (-u) := by
  simp [skew,mul_comm]

omit [Fintype X] in
theorem skew_hom (u v w : Label X) : skew (u+v) w = skew u w*skew v w := by
  simp [skew,AddChar.map_add_eq_mul]
  ring

omit [Fintype X] in
@[simp] theorem skew_self (u : Label X) : skew u u = 1 := by
  change u.2 u.1 * u.2 (-u.1) = _
  rw [mul_comm,back]

omit [Fintype X] in
@[simp] theorem skew_zero (u : Label X) : skew 0 u = 1 := by simp [skew]

omit [Fintype X] in
theorem skew_one (u v : Label X) : skew u v = 1 ↔ v.2 u.1 = u.2 v.1 := by
  change v.2 u.1 * u.2 (-v.1) = 1 ↔ _
  constructor
  · intro h
    rw [← one_mul (u.2 v.1),← h,mul_assoc,back,mul_one]
  intro h
  rw [h,mul_comm,back]

omit [Fintype X] in
theorem skew_sym (u v : Label X) : skew u v = 1 ↔ skew v u = 1 := by
  rw [skew_one,skew_one,eq_comm]

theorem perfect (u : Label X) : skew u=0 ↔ u=0 := by
  rw [AddChar.eq_zero_iff]
  constructor
  · intro h
    ext
    · by_contra ne
      obtain ⟨l,hl⟩ := (AddChar.exists_apply_ne_zero (a:=u.1)).mpr ne
      exact hl (by simpa [skew] using h (0,l))
    · rename_i x
      simpa [skew] using h (-x,0)
  · rintro rfl
    exact skew_zero

def perp (H : AddSubgroup (Label X)) : AddSubgroup (Label X) where
  carrier := {u | ∀ v ∈ H, skew v u = 1}
  zero_mem' := by simp
  add_mem' ha hb v hv := by rw [AddChar.map_add_eq_mul,ha v hv,hb v hv,mul_one]
  neg_mem' {u} ha v hv := by
    simpa [ha v hv] using back (skew v) u

omit [Fintype X] in
theorem mem_perp {H : AddSubgroup (Label X)} {u : Label X} :
    u ∈ perp H ↔ ∀ v ∈ H, skew u v = 1 := by
  change (∀ v ∈ H, skew v u = 1) ↔ _
  exact forall_congr' fun v => forall_congr' fun _ => skew_sym _ _

theorem perp_size (H : AddSubgroup (Label X)) :
    Fintype.card (perp H)*Fintype.card H = Fintype.card X ^ 2 := by
  have e (u : Label X) : (∑ v : H, skew u v) =
      if u ∈ perp H then (Fintype.card H:ℂ) else 0 := by
    change (∑ v : H, ((skew u).compAddMonoidHom H.subtype) v) = _
    rw [AddChar.sum_eq_ite]
    simp only [AddChar.eq_zero_iff,AddChar.compAddMonoidHom_apply,
      AddSubgroup.subtype_apply,Subtype.forall,mem_perp]
  have h (v : H) : (∑ u : Label X, skew u v) = if v=0 then (Fintype.card X:ℂ)^2 else 0 := by
    rw [show (∑ u : Label X, skew u v) = ∑ u, skew v u by
      simp_rw [skew_swap _ (v:Label X)]
      exact Equiv.sum_comp (Equiv.neg _) (skew (v:Label X))]
    simp [AddChar.sum_eq_ite,perfect,Label,Dual,Fintype.card_prod,sq]
  have t : (∑ u : Label X, ∑ v : H, skew u v) = (Fintype.card X:ℂ)^2 := by
    rw [sum_comm]; simp [h]
  simp only [e,← sum_filter] at t
  rw [sum_subtype _ (p:=fun u => u ∈ perp H) (by simp),sum_const,card_univ,nsmul_eq_mul] at t
  exact_mod_cast t

end
end AbelPauli
#print axioms AbelPauli.extend
#print axioms AbelPauli.perp_size
