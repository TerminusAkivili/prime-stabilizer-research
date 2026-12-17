import PlanarSites
open Finset ComplexConjugate RankTransfer
open scoped BigOperators Classical
namespace Planar
noncomputable section
namespace Valid
variable {K E F Z : Type} [Fintype K] [Zero E] [Field F] [Fintype F] [Fintype Z]
    {m b h : ℕ} {s : Schedule K E} {U : Gate K E F Z}
    {u : F → Equiv.Perm (Pair F)} (v : Valid s U u)
include v

theorem ideal : ∀ c : Code F h m, ∀ a a' : Fin m → Z,
    Aligned (program (b:=b) s U c a) (program s U c a') 0 := by
  intro c a a' q x y
  have eq (i : Fin m) :
      segment U c (a,a') (0 : Word K E m b) 0 (q,q) i (x i) (y i) =
        if x i=y i then 1 else 0 := by
    have z : localWord (0 : Word K E m b) i = 0 := rfl
    rw [segment,z,v.fixed,v.fixed,perm_join]
    simp [permK]
  rw [segment_prod s U c (a,a') 0 0 (q,q)]
  simp only [eq,Schedule.acceptAll,Schedule.accept,Pi.zero_apply,v.test,if_true,prod_const_one,
    Complex.ofReal_one,one_mul,Fintype.prod_boole,funext_iff]
  split_ifs <;> rfl

omit [Field F] in
theorem local_bound (t t' : F) (e f : K → E) :
    (𝔼 a : Pair Z, frob (cross (U t e a.1) (U t' f a.2))) ≤
      Fintype.card (Pair F)*((∏ k, s.rate k (e k))*(∏ k, s.rate k (f k))) :=
  (v.contract t e).gram (v.contract t' f) (prod_nonneg (fun _ _ => s.nonneg _ _))

theorem whole (c : Code F h m) (q : Pair (Controls F h)) (e f : Word K E m b) :
    (𝔼 a : Pair (Fin m → Z), ∏ i, frob (segment U c a e f q i)) ≤
    Fintype.card (Data F m)*(s.rates e * s.rates f) := by
  let g (i : Fin m) (w z : Z) := frob
    (cross (U (eval (c i) q.1) (localWord e i) w) (U (eval (c i) q.2) (localWord f i) z))
  have step (i : Fin m) (_ : i ∈ univ) := v.local_bound (eval (c i) q.1) (eval (c i) q.2)
    (localWord e i) (localWord f i)
  have hn (i : Fin m) (_ : i ∈ univ) : 0 ≤ (𝔼 a : Pair Z, g i a.1 a.2) :=
    expect_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  change (𝔼 a : Pair (Fin m → Z), ∏ i, g i (a.1 i) (a.2 i)) ≤ _
  rw [avg_sites]
  apply (prod_le_prod hn step).trans
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,Data,Fintype.card_fun,
    Nat.cast_pow,Schedule.rates,localWord]
  exact le_rfl

theorem action : Action s (program (m:=m) (b:=b) (h:=h) s U) := by
  refine ⟨v.ideal,?_⟩
  intro c q e f
  simp only [slice_prod,← mul_expect]
  have hn (w : Word K E m b) : 0 ≤ s.acceptAll w := by
    rcases s.acc_range w with h|h <;> simp [h]
  refine (mul_le_mul_of_nonneg_left (v.whole c q e f) (mul_nonneg (hn e) (hn f))).trans ?_
  unfold Schedule.value
  exact le_of_eq (by ring)

theorem off_mark (c : Code F h m) (q : Pair (Controls F h))
    (a : Pair (Fin m → Z)) (e f : Word K E m b) (S : Finset (Fin m)) (i : Fin m)
    (hi : i ∈ S) (hs : i ∉ s.scars S e ∪ s.scars S f) :
    ∃ d : ℂ, ∀ x y, segment U c a e f q i x y =
      d*permK ((u (eval (c i) q.2)).symm.trans (u (eval (c i) q.1))) x y := by
  have good (w : Word K E m b) (h : i ∉ s.scars S w) (k : K) :
      s.mark k (localWord w i k) = false := by
    by_contra! bad
    exact h (mem_filter.mpr ⟨hi,k,by simpa [localWord] using bad⟩)
  obtain ⟨d,hd⟩ := v.clean (eval (c i) q.1) _ (a.1 i) (good e
    (fun he => hs (mem_union_left _ he)))
  obtain ⟨d',hd'⟩ := v.clean (eval (c i) q.2) _ (a.2 i) (good f
    (fun hf => hs (mem_union_right _ hf)))
  exact ⟨d*conj d',scaled_join hd hd'⟩

end Valid
end
end Planar
#print axioms Planar.Valid.action
#print axioms Planar.Valid.off_mark

