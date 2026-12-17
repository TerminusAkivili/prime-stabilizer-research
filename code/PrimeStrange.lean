import StrangeTriple

open Finset Real RankTransfer Fidelity
open scoped Classical
namespace Fidelity
noncomputable section
theorem Stable.copies_bound {p : ℕ} [Fact p.Prime] {X : Type} [AddCommGroup X] [Fintype X]
    {f : X → ℂ} {a δ : ℝ} (h : Stable p δ f a) (n : ℕ) :
    Stable p δ (copies n f) (a^n) := by
  have t := Stable.joint_bound (V:=fun _ : Fin n => X)
    (u:=fun _ => f) (r:=fun _ => a) (fun _ => h)
  rw [prod_const,card_univ,Fintype.card_fin] at t
  convert t using 1
end
end Fidelity

namespace Qutrit
open Planar Planar.Bounds
noncomputable section

theorem rounding :
    1/4 + 3/4*exp (-(7/1000*log 2)/2) < exp (-(874/1000000*log 2))^3 := by
  have u : exp (-(7/1000*log 2)/2) ≤ 124697117/125000000 := by
    apply le_trans (exp_le_exp.mpr (show -(7/1000*log 2)/2 ≤
      -(7/2000)*(69314717/100000000) by linarith [down2]))
    exact reciprocal (by norm_num)
      (certificate 1000000000000564850656082 1002428960250797452527715
        (by norm_num [scale]) (by decide +kernel) (by norm_num [scale]))
  have l : 62386513/62500000 ≤ exp (-(874/1000000*log 2))^3 := by
    rw [← exp_nat_mul]
    have e : 62386513/62500000 ≤ exp (-(2622/1000000)*(693147191/1000000000)) :=
      certificate 999999999999576846152822 998184218594550764697820
        (by norm_num [scale]) (by decide +kernel) (by norm_num [scale])
    exact e.trans (exp_le_exp.mpr (by push_cast; linarith [up2]))
  linarith

theorem strange_rate :
    Stable 3 (7/1000*log 2) strange (exp (-(874/1000000*log 2))) :=
  Stable.unwrap (by decide : 0 < 3) (exp_pos _) ((triple_rate _).mono rounding.le)

variable {Ω : Type} [Nonempty Ω] (S : Ω → Spectrum)

/-- Corollary 6.3. This does not use the compact extraction lemma. -/
theorem strange_rank (corr : WireCorrelation (rectangles S)) (graph : Graphs S 3)
    (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (he : ε<1) :
    (1-ε^2)*(2:ℝ)^((874:ℝ)/1000000*n) ≤ Weyl.approxRank 3 ε (copies n strange) := by
  have h := (strange_rate.copies_bound n).bound
    (Fidelity.anchor (by decide) (fun _ hn => cubic_qutrit S corr graph hn))
  rw [← exp_nat_mul,mul_neg] at h
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    show log 2 * (874/1000000*n) = n*(874/1000000*log 2) by ring]
  exact Weyl.bound_approx (by decide) h (by rw [mass_copies,strange_mass,one_pow]) hε he

end
end Qutrit
#print axioms Qutrit.strange_rank
