import AbelCycle
import AbelChannel
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

omit [AddCommGroup X] in
theorem bracket_summands {I : Type} [Fintype I] (f : X → ℂ) (g : I → X → ℂ) :
    bracket f (∑ i, g i) = ∑ i, bracket f (g i) := by
  simp only [bracket, sum_apply, mul_sum]
  rw [sum_comm]

variable {H : AddSubgroup (Label X)} {p : ℕ} [Fact p.Prime]
namespace Draw
variable (hp : ∀ x:H,p • x=0)
variable (l : Lift H) (f : X → ℂ)
open PrimeFourier

def branch (i : Draw H) (s : ZMod p) : X → ℂ :=
  (l.restrict i.below).proj (mode hp i s) f

def row (z : Draw H × Label X) (t : ZMod p) :=
  if skew z.2 z.1.lab = 1 then ((l.restrict z.1.below).c (circle hp z.1 t))⁻¹ *
    ((along t z.1).2 z.2.1 * coeff f (z.2 + along t z.1)) else 0

theorem row_norm (i : Draw H) (u : Label X) (t : ZMod p) :
    ‖row hp l f (i,u) t‖^2=meets i (u+along t i) * energy f (u+along t i) := by
  rw [axis_shift]
  simp only [row,meets,energy]
  split
  · rw [norm_mul,norm_mul,norm_inv,mul_pow,inv_pow,Lift.unit,AddChar.norm_apply,one_mul,
      inv_one,one_mul]
  simp

theorem branch_coeff (i : Draw H) (s : ZMod p) (u : Label X) :
    (p:ℂ) * coeff (branch hp l f i s) u = four ZMod.stdAddChar (row hp l f (i,u)) s := by
  let r := l.restrict i.below
  let w := mode hp i s
  by_cases h : skew u i.lab = 1
  · have good : u∈perp (K i) := by
      apply mem_perp.mpr
      intro v hv
      exact two_chars (b:=0) (x:=i.lab) h v hv
    have k := r.on_left w f (shift u f)
    rw [r.commutes w f good] at k
    change (p:ℂ) * bracket (r.proj w f) (shift u (r.proj w f)) = _
    rw [← k,r.on_vec,size hp,shift_scale,bracket_scale,← mul_assoc,mul_inv_cancel₀
      (by exact_mod_cast NeZero.ne p),one_mul,shift_sum,bracket_summands,four]
    apply Fintype.sum_equiv (circle hp i).symm.toEquiv
    intro v
    obtain ⟨t,rfl⟩ := (circle hp i).surjective v
    rw [show (circle hp i).symm.toEquiv (circle hp i t)=t from (circle hp i).symm_apply_apply t]
    simp only [row,h,if_true,shift_scale,
      compose,bracket_scale,Lift.phase,inv_div,w,mode_eval]
    change (ZMod.stdAddChar (t*s)/r.c (circle hp i t)) *
      ((along t i).2 u.1 * coeff f (u+along t i)) = _
    rw [div_eq_mul_inv,mul_assoc]
  have z : coeff (branch hp l f i s) u=0 := by
    by_cases hz : branch hp l f i s = 0
    · simp [hz,coeff,bracket]
    by_contra hn
    have e := r.eigen w f ⟨i.lab, AddSubgroup.mem_zmultiples _⟩
    exact h ((skew_sym _ _).mpr (commutes hz e e hn))
  simp [z,four,row,h]

theorem fourth_sum [Nonempty (Draw H)] (hf : mass f=1) :
    (∑ z : Draw H × Label X, ∑ s : ZMod p,
      (‖four ZMod.stdAddChar (row hp l f z) s‖^2)^2) ≤
        p * Fintype.card (Draw H) * ((∑ v, energy f v^2) +
          ((p:ℝ)+2*(p:ℝ)^3)*(Fintype.card X*l.A f)) := by
  rw [← l.marginal f]
  exact PauliMoment.step_fourth (Fintype.card X) (by positivity) (energy f) (mask H)
    (fun u v => skew u v) (fun v => (skew v).map_add_eq_mul) (self_transform f)
    skew_conj lab (cut H) (fun v => ⟨sq_nonneg _,energy_le hf v⟩)
    (fun v => by unfold mask;split <;> norm_num) along meets (row hp l f)
    (along_add hp) (scale_perm hp) (fun i u => by unfold meets;split <;> norm_num)
    (incidence hp) (row_norm hp l f)
end Draw

end
end AbelPauli
#print axioms AbelPauli.Draw.branch_coeff
#print axioms AbelPauli.Draw.fourth_sum
