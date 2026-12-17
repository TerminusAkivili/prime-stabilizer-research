import TernaryGauge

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

theorem phase_form (a : Good k) (s x : W r) :
    (standard a).phase (signMap a s) (place a x)=
      (gauge (lin k x))⁻¹/ch (dot x s) := by
  simp [standard,Lift.phase]

theorem on_sector (a : Good k) (s : W r) (f : W n → ℂ) :
    (sector a s).proj f=(3^r:ℂ)⁻¹ • ∑ x,ch (dot x s) • disp (lin k x) f := by
  rw [sector_proj,Lift.on_vec,← (place a).toEquiv.sum_comp,a.card,Nat.cast_pow,Nat.cast_ofNat]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [show (place a).toEquiv x=place a x from rfl,phase_form,place_val,inv_div,div_inv_eq_mul,disp_act,mul_smul]

theorem resolution (a : Good k) : Resolution (group k) (sector a) := by
  refine ⟨sector_group a,fun f => ?_⟩
  simp only [sector_proj]
  exact ((Equiv.ofBijective _ (sign_bij a)).sum_comp (fun i => (standard a).proj i f)).trans
    ((standard a).recovers f)

theorem sector_disjoint (a : Good k) (e : s≠t) (f : W n → ℂ) :
    (sector a s).proj ((sector a t).proj f)=0 := by
  apply bracket_ext;intro g
  rw [← Code.adjoint,sector_proj,sector_proj,Lift.disjoint _ _ _ ((sign_bij a).1.ne e)]
  simp [bracket]

theorem nesting (a : Good k) (b : Ahead k v) (s : W r) (c : F) (f : W n → ℂ) :
    (sector a s).proj ((sector (a.next b) (sn s c)).proj f)=
      (sector (a.next b) (sn s c)).proj f := by
  rw [sector_proj,sector_proj]
  apply Lift.fixes
  intro u
  obtain ⟨x,rfl⟩ := (place a).surjective u
  have h := (standard (a.next b)).eigen (signMap (a.next b) (sn s c)) f (place (a.next b) (sn x 0))
  simpa only [place_val,phase_form,lin_sn,dot_sn,zero_mul,zero_smul,add_zero] using h

theorem extend_check (a : Good k) (b : Ahead k v) (s : W r) (c : F) :
    (sector a s).supports (sector (a.next b) (sn s c)).proj := by
  intro f
  apply bracket_ext;intro g
  rw [← Code.adjoint,← Code.adjoint,nesting a b,Code.adjoint]

theorem resolves_next (a : Good k) (b : Ahead k v) (s : W r) :
    resolves (sector a s) (fun c => sector (a.next b) (sn s c)) := by
  intro f
  have e (x : W r) (c : F) : (sector a s).proj ((sector (a.next b) (sn x c)).proj f)=
      if x=s then (sector (a.next b) (sn s c)).proj f else 0 := by
    split_ifs with h
    · subst x;exact nesting a b _ _ _
    conv_lhs => rhs;rw [← nesting a b x c f]
    exact sector_disjoint a (Ne.symm h) _
  conv_rhs => rhs;rw [← (resolution (a.next b)).sum f,
    ← (Fin.snocEquiv (fun _ : Fin (r+1) => F)).sum_comp]
  rw [Fintype.sum_prod_type,map_sum]
  apply sum_congr rfl
  intro c _
  rw [map_sum]
  change _=∑ x : W r,(sector a s).proj ((sector (a.next b) (sn x c)).proj f)
  simp [e]

end

end Ternary
#print axioms Ternary.on_sector
#print axioms Ternary.resolves_next
