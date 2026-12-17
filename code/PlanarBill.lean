import PlanarBlocks
open Finset Real RankTransfer
open scoped Classical BigOperators
namespace Planar
noncomputable section

variable {F I R Z K E J : Type} [Field F] [DecidableEq F] [Fintype F]
    [Fintype R] [Nonempty R]
    {h m b : ℕ} {u : F → Equiv.Perm (Pair F)}

def wireLog (F Q : Type) [Fintype F] [Fintype Q] (m : ℕ) := 4*m*dim F+2*dim Q

namespace Design

variable (D : Design F I R h m u)

def allowed (x : Corner) (r : FourChart x) (c : ℝ) : Prop :=
  ∀ (w : Code F h m) (k : I), k ∈ D.g.keys → ∀ i ∈ D.S w k,
    r.val (site (permK (D.tile w k i))) ≤ exp (4*dim F/x.wid-c)

def tax (x : Corner) (Q R : Type) [Fintype Q] [Fintype R] :=
  exp (2*(dim R-dim Q)/x.wid)

def bill (x : Corner) (d : ℝ) (w : Code F h m) :=
  tax x (Controls F h) R *
    ∑ k ∈ D.g.keys, ((m:ℝ)+1)*exp (-d*(D.S w k).card)

omit [Nonempty R] [DecidableEq F] in
theorem bill_nonneg (x : Corner) (d : ℝ) (w : Code F h m) : 0 ≤ D.bill x d w := by
  unfold bill tax
  exact mul_nonneg (exp_pos _).le (sum_nonneg fun _ _ => by positivity)

def Law (ρ : ℝ) : Prop := ∀ k ∈ D.g.keys, BinLaw m ρ (fun w => (D.S w k).card)
def Capacity (x : Corner) (q : ℝ) : Prop :=
  (D.g.keys.card:ℝ)*tax x (Controls F h) R ≤ exp (q*dim (Controls F h))

variable [Fintype K] [Fintype E] [DecidableEq K] [Zero E] [Fintype Z] [Fintype J]
    {s : Schedule K E} {U : Gate K E F Z} {l c d ρ q : ℝ} {x : Corner}

omit [DecidableEq F] in
theorem residual_bound (v : Valid s U u)
    (T : Phases (Word K E m b) J 0) (y : Word K E m b → ℂ)
    (j : Draw F K Z J m b h) (r : FourChart x) (priced : D.allowed x r c)
    (ok : CoverTest l c d) :
    r.val (pack (remove s (program s U) T y l D.marks j)) ≤
    exp (wireLog F (Controls F h) m/x.wid)*D.bill x d j.1 := by
  rw [D.regroup,pack_sum,bill,tax,← mul_assoc,← exp_add]
  have e : wireLog F (Controls F h) m/x.wid+2*(dim R-dim (Controls F h))/x.wid =
      (4*m*dim F+2*dim R)/x.wid := by unfold wireLog; ring
  rw [e,Finset.mul_sum]
  refine (r.sum _ _).trans (sum_le_sum ?_)
  intro k hk
  refine group_price (g:=D.g.legs k) r ok (priced _ k hk) (D.chunk s U T y j k) ?_
  intro e he
  have good := s.covered (mem_filter.mp he).2
  exact ⟨_,good.1,good.2,fun M hm => D.shared v T y j k e M hm⟩

omit [Nonempty R] [DecidableEq F] in
theorem average_bill (ok : D.Law ρ) (hp : 0 < ρ) (hp' : ρ < 1)
    (cap : D.Capacity x q) (d : ℝ) :
    (𝔼 w, D.bill x d w) ≤
      exp (q*dim (Controls F h) - m*decay ρ d + overhead m)/4 := by
  have sub (k : I) (hk : k ∈ D.g.keys) :
      (𝔼 w, exp (-d*(D.S w k).card)) = exp (-(m:ℝ)*decay ρ d) :=
    (ok k hk).price hp hp' d
  simp only [bill,← mul_expect,expect_sum_comm]
  have eq : (∑ k ∈ D.g.keys, 𝔼 w, exp (-d*(D.S w k).card)) =
      D.g.keys.card * exp (-(m:ℝ)*decay ρ d) := by
    rw [sum_congr rfl sub,sum_const,nsmul_eq_mul]
  rw [← Finset.mul_sum,eq,exp_add,sub_eq_add_neg,exp_add,neg_mul,← neg_mul, mul_div_assoc,
    overhead_exact]
  unfold Capacity at cap
  apply le_trans (le_of_eq _)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cap
      (exp_pos (-(m:ℝ)*decay ρ d)).le) (by positivity : 0 ≤ (m:ℝ)+1))
  ring

omit [Fintype R] [Nonempty R] [DecidableEq F] in
theorem measured (ok : D.Law ρ) (q : Pair (Controls F h)) (hq : q.1 ≠ q.2) :
    BinLaw m ρ (fun w => (D.marks w q).card) := ok _ ((D.g.proper q).mpr hq)

theorem differences_law (two : (2:F) ≠ 0) :
    (byDiff F h m).Law (2/(Fintype.card F:ℝ)) :=
  fun k hk => shear_law two k (mem_erase.mp hk).1

theorem ordered_law (two : (2:F) ≠ 0) (odd : ringChar F ≠ 2)
    {d : F} (hd : ¬IsSquare d) :
    (byOrder d h m).Law (coin (Fintype.card F)) :=
  fun q hq => bits_law two odd hd q.1 q.2 (mem_filter.mp hq).2

theorem differences_cap (F : Type) [Field F] [DecidableEq F] [Fintype F] (h m : ℕ) (x : Corner) :
    (byDiff F h m).Capacity x 1 := by
  unfold Capacity
  simp only [tax,sub_self,mul_zero,zero_div,exp_zero,mul_one,one_mul,dim]
  rw [exp_log (by positivity)]
  exact_mod_cast card_le_univ _

def multiple (x : Corner) := 2-2/x.wid

theorem multiple_pos (x : Corner) : 0 ≤ multiple x := by
  have h := x.width_ge
  exact sub_nonneg.mpr ((div_le_iff₀ x.width_pos).mpr (by linarith))

theorem ordered_cap (d : F) (h m : ℕ) (x : Corner) :
    (byOrder d h m).Capacity x (multiple x) := by
  have f : (Fintype.card (Controls F h):ℝ) = exp (dim (Controls F h)) := by
    rw [dim,exp_log (by positivity)]
  have h1 : ((byOrder d h m).g.keys.card:ℝ) ≤
      (Fintype.card (Controls F h):ℝ)*(Fintype.card (Controls F h):ℝ) := by
    rw [← Nat.cast_mul,← Fintype.card_prod]
    exact_mod_cast card_le_univ _
  unfold Capacity tax
  refine (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans ?_
  rw [f,← exp_add,← exp_add,dim_unit,multiple]
  exact le_of_eq (by congr 1; ring)

end Design
end
end Planar
#print axioms Planar.Design.residual_bound
#print axioms Planar.Design.average_bill

