import PlanarRoutes
open Finset Real RankTransfer Amplification CubicBound FlatAnchor
open scoped Classical BigOperators
namespace Planar
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {L : Type} [Fintype L]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)

def cubics (p n : ℕ) [Fact p.Prime] : Samples p n → ℂ := target ZMod.stdAddChar poly

theorem prepared (e : Samples p n) :
    coeff χ poly (cubics p n) e = (Fintype.card (Samples p n):ℂ)*delta 0 e := by
  have step (x : Samples p n) : χ (dot x e-poly x)*cubics p n x=χ (dot e x) := by
    rw [cubics,target,← AddChar.map_add_eq_mul,sub_add_cancel]
    simp [dot,mul_comm]
  simp only [coeff,step]
  by_cases h : e=0
  · simp [h,delta,dot]
  rw [vanish χ (ZMod.isPrimitive_stdAddChar p) _ h]
  simp [delta,h]

theorem delta_decomp (h : Decomposes (rays p n) L (cubics p n)) (k : ℕ) :
    Decomposes (block p n k) (Fin k → L) (delta 0) := by
  let A := image χ poly (rays p n)
  have h₀ : Decomposes A L (delta 0) := by
    obtain ⟨w,hw,e⟩ := dictionary χ poly _ h
    let a : ℂ := Fintype.card (Samples p n)
    have ha : a ≠ 0 := by unfold a; exact_mod_cast (Fintype.card_pos (α:=Samples p n)).ne'
    refine ⟨fun i => a⁻¹ • w i,fun i => FlatAnchor.scale χ poly scales _ _ (hw i),?_⟩
    rw [← Finset.smul_sum,e]
    funext t
    rw [Pi.smul_apply,smul_eq_mul,prepared]
    exact inv_mul_cancel_left₀ ha _
  have e : copies k (delta (0 : Samples p n)) = delta 0 := by
    funext x
    by_cases h : x=0
    · simp [h,copies,delta]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [copies,prod_eq_zero (mem_univ i) (show delta 0 (x i)=0 from if_neg hi)]
    simp [delta,h]
  rw [← e]
  exact decomposition_copies A k _ (CubicBound.tensor k) _ h₀

theorem delta_nonempty {V : Type} [Zero V] {A : Set (V → ℂ)}
    (h : Decomposes A L (delta 0)) : Nonempty L := by
  by_contra no
  haveI := not_nonempty_iff.mp no
  obtain ⟨w,_,e⟩ := h
  have t := congrFun e 0
  simp [delta] at t

theorem point_subtract {E Q X J : Type} [Fintype E] [Fintype X] [Fintype J] [Zero E]
    (T : Phases E J 0) (t : Pair J) (V U : E → Half Q X)
    (ideal : Aligned V U 0) (pick : Select Q E) (hp : ∀ q, pick q (0,0)) :
    full T t (delta 0) V U - kept T t (delta 0) V U pick = wire Q X := by
  apply sub_eq_zero.mp
  rw [subtract T t _ _ _ (by simp [delta]) ideal]
  funext x
  apply sum_eq_zero
  rintro ⟨a,b⟩ _
  by_cases ha : a=0
  · by_cases hb : b=0
    · simp [ha,hb,leftover,loose,hp]
    simp [pairW,delta,hb]
  simp [pairW,delta,ha]

variable {K E Z Q X J C : Type} [Fintype K] [DecidableEq K] [Zero E] [Fintype E]
  [Fintype J] [Fintype X] [Fintype Z] {s : Schedule K E} {m b : ℕ}
  {G : Machine K E C Z Q X m b}

theorem exact_side (hs : ∀ k, s.mark k 0=false) (h : Action s G)
    (T : Phases (Word K E m b) J 0) (S : C → Pair Q → Finset (Fin m))
    (j : Record K C Z J m b) :
    side G T (delta 0) j - remove s G T (delta 0) 0 S j = wire Q X := by
  apply point_subtract _ _ _ _ (ideal_run h _ _ _)
  intro q
  simp [rule,Schedule.trim,Schedule.count,hs]

theorem select_le {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) {a : ℝ}
    (he : (𝔼 i, f i) ≤ a) : ∃ i, f i ≤ a := by
  have h : (∑ i, f i) ≤ ∑ _ : I, a := by
    simpa using avg_le_iff.mp he
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨i,hi⟩
end
end Planar
#print axioms Planar.delta_decomp
#print axioms Planar.exact_side
