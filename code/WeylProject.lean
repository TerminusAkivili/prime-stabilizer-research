import WeylCartan

/- Fourier projection on a commuting set, using all linear forms on
the ambient space. Repeated outcomes in the restricted dual occur
with the same multiplicity and cancel. -/
open Finset RankTransfer RegisterPath ComplexConjugate Fidelity
open scoped Classical
namespace Weyl
noncomputable section
attribute [local instance] Gauss.dualFinite
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [Fintype X]
    [AddCommGroup Y] [Module (ZMod p) Y] [Fintype Y] {f g : X → ℂ}

variable {H : Finset (Label p X)}
abbrev L (p : ℕ) [Fact p.Prime] (X : Type) [AddCommGroup X]
    [Module (ZMod p) X] := Dual p (Label p X)

def chirp (l : L p X) (u : Label p X) := l u + u.2 u.1 / 2

def project (H : Finset (Label p X)) (l : L p X) (f : X → ℂ) (x : X) :=
  ∑ u ∈ H, χ (chirp l u)*shift u f x

omit [Fintype X] in
theorem Maximal.eigen (hm : Maximal H) (odd : (2:F)≠0) (l : L p X) (f : X → ℂ) :
    Eigen H (project H l f) := by
  intro v hv
  refine ⟨χ (-chirp l v),PrimeFourier.char_ne _ _,?_⟩
  funext x
  simp only [shift,project,Pi.smul_apply,smul_eq_mul,mul_sum]
  refine sum_nbij' (fun u => u+v) (fun u => u-v)
    (fun _ hu => hm.add hu hv) (fun _ hu => hm.sub hu hv)
    (fun _ _ => add_sub_cancel_right _ _) (fun _ _ => sub_add_cancel _ _) ?_
  intro u hu
  have e : v.2 x + (chirp l u+u.2 (x+v.1)) =
      -chirp l v + (chirp l (u+v)+(u+v).2 x) := by
    simp only [chirp,map_add,Prod.fst_add,Prod.snd_add,LinearMap.add_apply,(hm u).mp hu v hv]
    field_simp
    ring
  simp only [Prod.fst_add,show x+v.1+u.1=x+(u.1+v.1) by abel,← mul_assoc,
    ← AddChar.map_add_eq_mul]
  rw [e]

theorem block_parseval (H : Finset (Label p X)) (g : Label p X → ℂ) :
    (∑ l : L p X, ‖∑ u ∈ H, χ (chirp l u)*g u‖^2) =
    (Fintype.card (Label p X):ℝ) * ∑ u ∈ H, ‖g u‖^2 := by
  have t := transform p (fun u : Label p X => if u∈H then χ (u.2 u.1/2)*g u else 0)
  have e (u : Label p X) :
      ‖(if u∈H then χ (u.2 u.1/2)*g u else (0:ℂ))‖^2 = if u∈H then ‖g u‖^2 else 0 := by
    split <;> simp
  simpa only [mass,e,mul_ite,mul_zero,sum_ite_mem,univ_inter,chirp,AddChar.map_add_eq_mul,
    mul_assoc] using t

theorem project_mass (H : Finset (Label p X)) (hf : mass f=1) :
    (∑ l : L p X, mass (project H l f)) =
      (Fintype.card (Label p X):ℝ) * H.card := by
  have e (x : X) : (∑ l : L p X, ‖project H l f x‖^2) =
      (Fintype.card (Label p X):ℝ) * ∑ u ∈ H, ‖shift u f x‖^2 :=
    block_parseval H (fun u => shift u f x)
  unfold mass
  rw [sum_comm]
  simp only [e,← Finset.mul_sum]
  rw [sum_comm]
  have k (u : Label p X) : ∑ x, ‖shift u f x‖^2 = 1 := (shift_mass u f).trans hf
  simp only [k,sum_const,nsmul_eq_mul,mul_one]

theorem project_energy (H : Finset (Label p X)) (f : X → ℂ) :
    (∑ l : L p X, ‖bracket f (project H l f)‖^2) =
    (Fintype.card (Label p X):ℝ)*∑ u ∈ H, energy f u := by
  have e (l : L p X) : bracket f (project H l f)=∑ u ∈ H, χ (chirp l u)*coeff f u := by
    simp only [bracket,project,coeff,Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => mul_left_comm _ _ _))
  simp only [e]
  exact block_parseval H (coeff f)

theorem Maximal.weight (hm : Maximal H) (odd : (2:F)≠0) (hf : mass f=1) {b : ℝ}
    (hb : 0 ≤ b) (hi : ∀ g : X → ℂ, PauliLine.Ray p g → ‖bracket f g‖^2 ≤ b*mass g) :
    (∑ u ∈ H, energy f u) ≤ b*Fintype.card X := by
  have hD : 0 < (Fintype.card (Label p X) : ℝ) := by positivity
  have h (l : L p X) :
      ‖bracket f (project H l f)‖^2 ≤ b*mass (project H l f) := by
    by_cases hn : project H l f=0
    · simp [hn,mass,bracket]
    exact hi _ (hm.line (hm.eigen odd l f) hn)
  have h0 : ∃ l : L p X, project H l f ≠ 0 := by
    by_contra! he
    have e := project_mass H hf
    have hc : 0 < H.card := card_pos.mpr ⟨0,hm.zero⟩
    simp only [he,(mass_zero _).mpr rfl,sum_const_zero] at e
    exact (show 0 < (Fintype.card (Label p X):ℝ)*H.card by positivity).ne' e.symm
  obtain ⟨l,hl⟩ := h0
  have e := sum_le_sum (s:=univ) (fun l _ => h l)
  rw [project_energy,← Finset.mul_sum,project_mass H hf,mul_left_comm b] at e
  exact (le_of_mul_le_mul_left e hD).trans
    (mul_le_mul_of_nonneg_left ((hm.eigen odd l f).card_le hl) hb)

end
end Weyl
#print axioms Weyl.Maximal.weight
