import SynthReverse
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
    [AddCommGroup Z] [Fintype Z] {f g : X → ℂ} {A : Op X Y} {B : Op Y Z}
    {u : Label X}
open Postselect (Triple cubic)
open RegisterPath (normal normal_sq normal_ne)
open Planar (cubicUnit unit_cubic)
variable {s : Bench p} {I J : Type} [Fintype I] [Fintype J]
    {F : s.Θ → I → Op X Y} {G : s.Θ → J → Op Y Z}

/-- Apply A at the selected classical addresses, retaining those addresses. -/
def control {X Y : Type} (P : Y → Prop) (A : Op X X) : Op (X×Y) (X×Y) where
  toFun f t := if P t.2 then extendOp A f t else f t
  map_add' f g := by funext t;by_cases e : P t.2 <;> simp [e]
  map_smul' r f := by funext t;by_cases e : P t.2 <;> simp [e]

variable {P : Y → Prop} {T U : Op X X}

omit [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] in
theorem control_column (P : Y → Prop) (T : Op X X) (f : X×Y → ℂ) (y : Y) :
    column (control P T f) y=if P y then T (column f y) else column f y := by
  funext x;by_cases e : P y <;> simp [column,control,e,extendOp,along]

omit [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] in
theorem control_comp (P : Y → Prop) (T U : Op X X) :
    control P (U.comp T)=(control P U).comp (control P T) := by
  apply LinearMap.ext;intro f;funext ⟨x,y⟩
  change column (control P _ f) y x = column (control P U (control P T f)) y x
  by_cases v : P y <;> simp [control_column,v]

theorem control_diag (s : Bench p) (e : Elementary p X) (d : Elementary p Y)
    (P : Y → Prop) (f : X → ℂ) (g : ∀ x,f x^period p=1) :
    Gate s (control P (diag f)) := by
  let w (a : X×Y) := if P a.2 then f a.1 else 1
  have r : control P (diag f)=diag w := by
    apply LinearMap.ext;intro v;funext ⟨x,y⟩
    change column (control P _ v) y x=w (x,y)*v (x,y)
    rw [control_column];by_cases u : P y <;> simp only [w,u,if_true,if_false,one_mul] <;> rfl
  rw [r]
  exact phase_table s (both e d) w (fun a => by unfold w;split;exact g _;exact one_pow _)

def rotateBy (F : Clifford X X) (U : Op X X) :=
  F.map.toLinearMap.comp (U.comp F.symm.map.toLinearMap)

theorem control_rotate (F : Clifford X X) (h : Gate s (control P T)) :
    Gate s (control P (rotateBy F T)) := by
  have r : control P (rotateBy F T)=(extendOp F.map.toLinearMap).comp
      ((control P T).comp (extendOp F.symm.map.toLinearMap)) := by
    apply LinearMap.ext;intro f;funext ⟨x,y⟩
    change column (control P (rotateBy F T) f) y x=
      F.map (column (control P T (extendOp F.symm.map.toLinearMap f)) y) x
    rw [control_column,control_column]
    change _=F.map (if P y then T (F.map.symm (column f y)) else F.map.symm (column f y)) x
    by_cases u : P y
    · rw [if_pos u,if_pos u];rfl
    rw [if_neg u,if_neg u,F.map.apply_symm_apply]
  rw [r]
  exact (((turn s F.symm).side Y).seq h).seq ((turn s F).side Y)

def mixing (F : Clifford X X) (f : X → ℂ) :=
  (diag f).comp ((rotateBy F (diag f)).comp (diag f))

theorem control_mixing (s : Bench p) (e : Elementary p X) (d : Elementary p Y)
    (P : Y → Prop) (F : Clifford X X) (g : ∀ x,f x^period p=1) :
    Gate s (control P (mixing F f)) := by
  have a := control_diag s e d P f g
  rw [mixing,control_comp,control_comp]
  exact (a.seq (control_rotate F a)).seq a

theorem adj_mixing (F : Clifford X X) (f : X → ℂ) :
    adj (mixing F f)=mixing F (fun x => conj (f x)) := by
  simp only [mixing,rotateBy,adj_comp,adj_turn,adj_diag]
  rfl

theorem mixing_gram (F : Clifford X X) (a : ∀ x,‖f x‖=1) :
    Preserves (mixing F f) := by
  have d : Preserves (diag f) := diag_gram a
  have k : Preserves F.symm.map.toLinearMap := F.symm.gram
  exact (d.seq (k.seq (d.seq F.gram))).seq d

end
end Synthesis
#print axioms Synthesis.control_mixing
#print axioms Synthesis.adj_mixing
#print axioms Synthesis.mixing_gram
