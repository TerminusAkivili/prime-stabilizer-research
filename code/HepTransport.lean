import HepMove

namespace Heptad
open Finset RankTransfer ComplexConjugate AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open SevenBits (bit wt pm)
open SevenFlags (Labels phase)
open scoped Classical BigOperators
noncomputable section
variable {n i j a b c d r u v w : ℕ}
variable {x y : ℂ} {ψ : Inp} {f g : Reg → ℂ} {s t : Code Reg}
   {A : Op Reg Out} {l m : Labels}
variable {π τ : Perm}

theorem gate_obs (π : Perm) (a : ℕ) (f : Reg → ℂ) :
    obs (place π a) ((gate π).map f)=(gate π).map (obs a f) := by
  rw [obs,obs,LinearMap.smul_apply,LinearMap.smul_apply,phaseI,place_phase,place_lab,map_smul]
  apply congrArg ((phaseI a)⁻¹ • ·)
  funext y
  let e := shuffle π
  change (lab a).2 (e.symm y)*f (e.symm (y+e (lab a).1)) =
    (lab a).2 (e.symm y)*f (e.symm y+(lab a).1)
  rw [map_add,e.symm_apply_apply]

theorem Moved.proj (h : Moved π s t) (f : Reg → ℂ) :
    t.proj ((gate π).map f)=(gate π).map (s.proj f) := by
  have n : (Fintype.card s.group:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  apply smul_right_injective _ n
  dsimp only
  rw [← map_smul (gate π).map,← (display s).average,← h.size,← (h.fits (display s)).average,
    List.map_map,map_list_sum,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun a _ => gate_obs π a f)

theorem Moved.ready (h : Moved π s t) (p : Ready s) : Ready t := by
  have sz : Terminal t := h.size.trans p.size
  obtain ⟨A,d,v,x,y,n⟩ := p
  obtain ⟨T,w⟩ := v.line
  refine Ready.start sz (d.live.safe.comp (gate π.symm).safe) ?_ ⟨from_line T ?_,x,y,?_⟩
  · intro f
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,← h.symm.proj,d.support];rfl
  · intro a b
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,gate_input]
    exact w _ _
  simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,gate_input] using n

theorem Moved.inside {z r : Code Reg} (h : Moved π s t) (k : Moved π z r)
    (p : Inside s z) : Inside t r := by
  intro a q;rw [h.symm a] at q;rw [k.symm a];exact p _ q

end

end Heptad
#print axioms Heptad.Moved.proj
#print axioms Heptad.Moved.ready
#print axioms Heptad.Moved.inside
