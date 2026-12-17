import TernaryList
import AbelTranscript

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

variable {y y' : Q → ℂ} {m : ℤ} {A : Op (W n) Q} {a : Good k} {p : L}

open StrangePhase
open StrangeCubic (Three T U Flat Same)
variable {u u' : T}

variable {R : Type} [AddCommGroup R] [Fintype R]

def routeData (R : Type) [AddCommGroup R] : Q × Q × R ≃+ Q × Q × R where
  toFun x := (x.1-x.2.1,x.2)
  invFun x := (x.1+x.2.1,x.2)
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' _ _ := by simp;abel

def inject (R : Type) [AddCommGroup R] [Fintype R] : Op (Q × Q × R) (Q × R) :=
  (AbelPauli.rows 0).comp (Clifford.rename (routeData R)).map.toLinearMap

theorem inject_branch (R : Type) [AddCommGroup R] [Fintype R] :
    Branch 3 (inject R) :=
  (Schedule.read.single 0).comp (Branch.turn 3 (.rename (routeData R)))

def dataPhase (z : ℂ) (f : Q × R → ℂ) (x : Q × R) := ket (tilted z) x.1*f x
def normal3 : ℂ := ((Real.sqrt 3:ℝ):ℂ)⁻¹
def phaseState (z : ℂ) := normal3 • ket (tilted z)

theorem normal3_sq : ‖normal3‖^2=1/3 := by
  rw [normal3,norm_inv,inv_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by norm_num),one_div]

theorem flat_tilted {z : ℂ} (h : U z) : Flat (tilted z) :=
  ⟨by simp [tilted,StrangeCubic.U],h,by simp [tilted,StrangeCubic.U]⟩

theorem phase_unit {z : ℂ} (h : U z) : mass (phaseState z)=1 := by
  rw [phaseState,mass_scale,normal3_sq,ket_mass (flat_tilted h)]
  norm_num

omit [AddCommGroup R] in
theorem phase_preserves {z : ℂ} (h : U z) (u : Q × R → ℂ) :
    mass (dataPhase z u)=mass u := by
  simp only [mass,dataPhase,norm_mul,ket_norm (flat_tilted h),one_mul]

theorem injection (z c : ℂ) (u : Q × R → ℂ) :
    inject R (pair (c • ket (tilted z)) u)=c • dataPhase z u := by
  funext x
  change (c*ket (tilted z) (0+x.1))*u x=c*(ket (tilted z) x.1*u x)
  rw [zero_add,mul_assoc]

theorem injection_mass {z : ℂ} (h : U z) (u : Q × R → ℂ) :
    inject R (pair (phaseState z) u)=normal3 • dataPhase z u ∧
    mass (inject R (pair (phaseState z) u))=mass u/3 := by
  rw [phaseState,injection,mass_scale,normal3_sq,phase_preserves h]
  exact ⟨rfl,by ring⟩

theorem corrected (h : Orbit y (ket (tilted ξ))) :
    ∃ (T : Clifford Q Q) (c : ℂ),c≠0 ∧ T.map y=c • ket (tilted ξ) ∧
      ‖c‖^2=mass y/3 := by
  obtain ⟨T,c,n,e⟩ := h
  have m : T.map y=c⁻¹ • ket (tilted ξ) := by rw [e,inv_smul_smul₀ n]
  have t := T.mass_eq y
  rw [m,mass_scale,ket_mass (flat_tilted unitXi)] at t
  exact ⟨T,c⁻¹,inv_ne_zero n,m,by linarith⟩

/-- One offline adaptive preparation followed by the zero-difference
injection. The same correction works for all data and reference states. -/
theorem phase_protocol :
    ∃ (J : Type) (_ : Fintype J) (A : J → Op (W 6) Q)
      (L : J → Clifford Q Q) (c : J → ℂ),
      Transcript 3 LinearMap.id A ∧
      (∀ i,c i≠0 ∧ (L i).map (A i (strange 6)) = c i • ket (tilted ξ)) ∧
      ∀ (R : Type) [AddCommGroup R] [Fintype R] (u : Q × R → ℂ),
        (∀ i,inject R (pair ((L i).map (A i (strange 6))) u) = c i • dataPhase ξ u) ∧
        ∑ i,mass (inject R (pair ((L i).map (A i (strange 6))) u))=(7/32)*mass u := by
  obtain ⟨v,h,e⟩ := (strange_optimal (n:=6) (by decide) (by decide) .pos).2.1
  obtain ⟨J,m,A,j,t,b⟩ := Run.records h
  choose L c g using fun i => corrected (t i)
  refine ⟨J,m,A,L,c,j,fun i => ⟨(g i).1,(g i).2.1⟩,?_⟩
  intro R _ _ u
  have z (i : J) : inject R (pair ((L i).map (A i (strange 6))) u) = c i • dataPhase ξ u := by
    rw [(g i).2.1,injection]
  refine ⟨z,?_⟩
  simp only [z,mass_scale,phase_preserves unitXi,fun i => (g i).2.2,← sum_mul,← sum_div,b,e]
  norm_num [adaptiveTable]
end

end Ternary
#print axioms Ternary.inject_branch
#print axioms Ternary.injection_mass
#print axioms Ternary.corrected

#print axioms Ternary.phase_protocol
