import FidelityTwirl

/- Compact extraction. The constant is uniform on an entire compact
set of nonstabilizers. Its construction uses only the finite menu and
a full instrument, including every nonselected outcome. -/
open Finset RankTransfer RegisterPath ComplexConjugate
open scoped Classical
namespace Fidelity
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Fintype X] [Fintype Y] [Fintype Z]
    {f : X → ℂ} {g : Y → ℂ} {a b δ : ℝ}

open Real Postselect
variable {J : Type} [Fintype J] [Module (ZMod p) X]

theorem Gate.reward [Zero J] {K : J → Kernel X Y} (h : Gate p K)
    (f : X → ℂ) (loss : ℝ)
    (ok : Good p δ (act (K 0) f) (mass (act (K 0) f)*loss)) :
    Good p δ f (mass f - mass (act (K 0) f)*(1-loss)) := by
  let w (j : J) := mass (act (K j) f) - (if j=0 then mass (act (K 0) f)*(1-loss) else 0)
  have e : ∑ j, w j = mass f - mass (act (K 0) f)*(1-loss) := by
    simp [w,sum_sub_distrib,h.conserves]
  rw [← e]
  apply h.good
  intro j
  by_cases hj : j=0
  · subst j
    unfold w
    rw [if_pos rfl,show ∀ a : ℝ, a-a*(1-loss)=a*loss from fun a => by ring]
    exact ok
  simpa [w,hj] using Good.trivial p δ (act (K j) f)

theorem reward {K : Kernel X (Triple p)} (h : Gauss.Form p K) :
    ∃ w : ℝ, 0 < w ∧ ∀ (f : X → ℂ) (a : ℂ), act K f = a • cubic →
    Good p δ f (mass f-w*mass (act K f)*(1-exp (-δ))) := by
  by_cases hn : K=0
  · subst K
    refine ⟨1,one_pos,fun f _ _ => ?_⟩
    have e : act (0 : Kernel X (Triple p)) f = 0 := by funext y; simp [act]
    rw [e,(mass_zero _).mpr rfl]
    simpa using Good.trivial p δ f
  letI := Gauss.dualFinite p X
  obtain ⟨c,hc,t⟩ := twirl_gate h hn
  refine ⟨‖c‖^2,pow_pos (norm_pos_iff.mpr hc) _,fun f a e => ?_⟩
  have he := t.reward (δ:=δ) f (exp (-δ)) (by
    rw [twirl_zero,e,mass_scale,mass_scale,mul_assoc,mul_assoc]
    exact ((Good.cubic_one p δ).scale a).scale c)
  rwa [twirl_zero,mass_scale] at he

omit [Module (ZMod p) X] in
theorem average [Nonempty J] (u : J → ℝ) (h : ∀ j, Good p δ f (u j)) :
    Good p δ f ((∑ j, u j) / Fintype.card J) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image univ u univ_nonempty
  apply (h j).mono
  rw [le_div_iff₀ (by positivity),mul_comm]
  simpa using sum_le_sum (s:=univ) (fun i hi => hj i hi)

theorem count_pos (odd : p≠2) : 0 < count p := by
  have hh := (Fact.out : p.Prime).two_le
  have h : 0 < p-2 := by omega
  unfold count
  positivity

theorem compact_gain (odd : (2:F) ≠ 0) (hd : 0 < δ)
    (S : Set (X → ℂ)) (hc : IsCompact S)
    (hs : ∀ f ∈ S, mass f=1 ∧ ¬PauliLine.Ray p f) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ f ∈ S, Good p δ (copies (count p) f) r := by
  have ho : p≠2 := by intro k; subst p; exact odd (by simpa using (CharP.cast_eq_zero (ZMod 2) 2))
  letI := has_plan p X
  choose K hK k using kernels (X:=X) odd
  choose w hw t using fun s => reward (δ:=δ) (hK s)
  let d : ℝ := Fintype.card (Plan p X)
  have hD : 0 < d := by unfold d; positivity
  obtain ⟨q,hq,lq,lo⟩ := Postselect.uniform ho (fun s => w s / d)
    (fun s => div_pos (hw s) hD) S hc (fun f hf => by
      refine ⟨?_,(hs f hf).2⟩
      intro hz
      have eq := (mass_zero f).mpr hz
      rw [(hs f hf).1] at eq
      exact one_ne_zero eq)
  have hp : 0 < 1-exp (-δ) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  refine ⟨1-q*(1-exp (-δ)),?_,sub_lt_self _ (mul_pos hq hp),?_⟩
  · nlinarith [mul_pos hq (exp_pos (-δ))]
  intro f hf
  have hi (s : Plan p X) : Good p δ (copies (count p) f)
      (1-w s*mass (play s f)*(1-exp (-δ))) := by
    obtain ⟨a,ha⟩ := (extraction ho).2.2.1 s f
    have e := t s (copies (count p) f) a (by rw [k]; exact funext ha)
    rwa [k,mass_copies,(hs f hf).1,one_pow] at e
  apply (average _ hi).mono
  apply le_trans _ (sub_le_sub_left (mul_le_mul_of_nonneg_right (lo f hf) hp.le) 1)
  apply le_of_eq
  unfold yieldOn
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sub_div,
    div_self hD.ne',← sum_mul]
  congr 1
  rw [Finset.sum_mul,sum_div,Finset.sum_mul (f:=fun i => w i / d * mass (play i f))]
  apply sum_congr rfl
  intro i _
  change w i*mass (play i f)*(1-exp (-δ))/d = _
  ring

theorem compact_rate (odd : (2:F) ≠ 0) (hd : 0 < δ)
    (S : Set (X → ℂ)) (hc : IsCompact S)
    (hs : ∀ f ∈ S, mass f=1 ∧ ¬PauliLine.Ray p f) :
    ∃ c : ℝ, 0 < c ∧ ∀ f ∈ S, Stable p δ f (exp (-c)) := by
  obtain ⟨r,hr,hr1,ok⟩ := compact_gain odd hd S hc hs
  have hk := count_pos (p:=p) (by intro k; subst p; exact odd (by simpa using (CharP.cast_eq_zero (ZMod 2) 2)))
  have hk' : 0 < (count p:ℝ) := by positivity
  refine ⟨-(log r/count p),neg_pos.mpr (div_neg_of_neg_of_pos (log_neg hr hr1) hk'),?_⟩
  intro f hf
  apply Stable.unwrap hk (exp_pos _)
  rw [neg_neg,← exp_nat_mul,mul_div_cancel₀ _ hk'.ne',exp_log hr]
  exact (ok f hf).stable

end
end Fidelity
#print axioms Fidelity.compact_rate
