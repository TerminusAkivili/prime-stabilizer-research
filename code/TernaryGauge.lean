import TernaryGrow

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

open AbelPauli RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {k h : Fin r → V n} {s t : W r} {v x z : V n} {f g : W n → ℂ}
    {K : AddSubgroup (Label (W n))}

/-- X^q Z^r with the factor ω^(q·r/2), in the pullback convention for shifts. -/
def gauge (v : V n) := ch (dot v.1 v.2)
def disp (v : V n) : Op (W n) (W n) := gauge v • op (lab n v)

theorem disp_act (v : V n) (f : W n → ℂ) :
    disp v f=gauge v • shift (lab n v) f := rfl

@[simp] theorem gauge_norm (v : V n) : ‖gauge v‖^2=1 := by
  rw [← Complex.normSq_eq_norm_sq,gauge,ch_abs]
theorem gauge_ne (v : V n) : gauge v≠0 := ch_ne _

theorem gauge_law (u v : V n) :
    gauge u*gauge v*(lab n v).2 (lab n u).1=ch (area u v)*gauge (u+v) := by
  change ch _*ch _*ch (dot v.2 (-u.1))=ch _*ch (dot (u.1+v.1) (u.2+v.2))
  simp only [← ch_add,dot_neg',area,dot_add,dot_add']
  rw [dot_flip v.2 u.1,dot_flip v.1 u.2]
  have e := (by decide : ∀ t : F,-t=t+t) (dot u.1 v.2)
  rw [e];congr 1;ring

theorem disp_law (u v : V n) (f : W n → ℂ) :
    disp u (disp v f)=ch (area u v) • disp (u+v) f := by
  rw [disp_act,disp_act,disp_act,shift_scale,compose,smul_smul,smul_smul,gauge_law,
    map_add,mul_smul]

theorem disp_zero (f : W n → ℂ) : disp 0 f=f := by simp [disp_act,gauge,dot]

theorem cocycle (u v : V n) (h : area u v=0) :
    (gauge u)⁻¹*(gauge v)⁻¹=(lab n v).2 (lab n u).1*(gauge (u+v))⁻¹ := by
  have e := gauge_law u v
  rw [h,ch_0,one_mul] at e
  apply mul_right_cancel₀ (gauge_ne (u+v))
  rw [mul_assoc ((lab n v).2 _),inv_mul_cancel₀ (gauge_ne _),mul_one,← e,← mul_inv,
    inv_mul_cancel_left₀ (mul_ne_zero (gauge_ne _) (gauge_ne _))]

def standard (a : Good k) : Lift (group k) where
  c u := (gauge ((lab n).symm u.val))⁻¹
  unit u := by rw [norm_inv,inv_pow,gauge_norm,inv_one]
  zero := by simp [gauge,dot]
  product u v := by
    obtain ⟨i,rfl⟩ := (place a).surjective u
    obtain ⟨j,rfl⟩ := (place a).surjective v
    simp only [AddSubgroup.coe_add,place_val,map_add,AddEquiv.symm_apply_apply]
    apply cocycle
    have e := a.iso_group (place a j).property _ (place a i).property
    rwa [place_val,place_val,skew_lab,ch_eq_one,neg_eq_zero] at e

def sector (a : Good k) (s : W r) : Code (W n) where
  group := group k
  sign := {
    c := (standard a).phase (signMap a s)
    unit := (standard a).phase_unit _
    zero := by simp [Lift.phase,(standard a).zero]
    product := (standard a).mult _ }

theorem sector_group (a : Good k) (s : W r) : (sector a s).group=group k := rfl

theorem sector_proj (a : Good k) (s : W r) :
    (sector a s).proj=(standard a).proj (signMap a s) := by
  apply LinearMap.ext;intro f
  have z (x : (sector a s).group) : (sector a s).sign.phase 0 x=(standard a).phase (signMap a s) x := by
    rw [Lift.phase,show (0:Dual (sector a s).group) x=1 from rfl,div_one];rfl
  rw [Code.proj,Lift.on_vec,Lift.on_vec]
  simp only [z];rfl

end

end Ternary
#print axioms Ternary.disp_law
#print axioms Ternary.sector_proj
