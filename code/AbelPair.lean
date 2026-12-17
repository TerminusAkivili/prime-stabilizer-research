import AbelCliff
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

def left (Y : Type) [AddCommGroup Y] : Label X →+ Label (X × Y) where
  toFun v := ((v.1,0),v.2.compAddMonoidHom (AddMonoidHom.fst X Y))
  map_zero' := rfl
  map_add' _ _ := Prod.ext (Prod.ext rfl (add_zero _).symm) rfl

def right (X : Type) [AddCommGroup X] : Label Y →+ Label (X × Y) where
  toFun v := ((0,v.1),v.2.compAddMonoidHom (AddMonoidHom.snd X Y))
  map_zero' := rfl
  map_add' _ _ := Prod.ext (Prod.ext (add_zero _).symm rfl) rfl

def merge (u : Label X) (v : Label Y) := left Y u + right X v

omit [Fintype X] [Fintype Y] in
theorem unmerge (w : Label (X × Y)) : ∃ u v, w=merge u v := by
  refine ⟨(w.1.1,w.2.compAddMonoidHom (AddMonoidHom.inl X Y)),
    (w.1.2,w.2.compAddMonoidHom (AddMonoidHom.inr X Y)),Prod.ext ?_ ?_⟩
  · simp [merge,left,right]
  · apply DFunLike.ext
    rintro ⟨x,y⟩
    change w.2 (x,y) = w.2 (x,0)*w.2 (0,y)
    rw [← AddChar.map_add_eq_mul];simp

omit [Fintype X] [Fintype Y] in
theorem left_inj (X Y : Type) [AddCommGroup X] [AddCommGroup Y] :
    Function.Injective (left (X:=X) Y) := by
  intro u v h
  refine Prod.ext ?_ ?_
  · exact congrArg (fun a : Label (X × Y) => a.1.1) h
  exact DFunLike.ext _ _ (fun x => congrArg (fun a : Label (X × Y) => a.2 (x,0)) h)

omit [Fintype X] [Fintype Y] in
theorem right_inj (X Y : Type) [AddCommGroup X] [AddCommGroup Y] :
    Function.Injective (right (Y:=Y) X) := by
  intro u v h
  apply Prod.ext (congrArg (fun a : Label (X × Y) => a.1.2) h)
  exact DFunLike.ext _ _ (fun y => congrArg (fun a : Label (X × Y) => a.2 (0,y)) h)

omit [Fintype X] [Fintype Y] in
theorem skew_left (x u : Label X) (v : Label Y) :
    skew (left Y x) (merge u v)=skew x u := by
  simp [skew,merge,left,right]

omit [Fintype X] [Fintype Y] in
theorem skew_right (y v : Label Y) (u : Label X) :
    skew (right X y) (merge u v)=skew y v := by
  simp [skew,merge,left,right]

variable {F : X × Y → ℂ} {u : Label X} {v : Label Y} {a : ℂ}

def column (F : X × Y → ℂ) (y : Y) (x : X) := F (x,y)
def row (F : X × Y → ℂ) (x : X) (y : Y) := F (x,y)
def pair (f : X → ℂ) (g : Y → ℂ) (t : X × Y) := f t.1*g t.2

omit [Fintype X] [Fintype Y] in
theorem left_eigen : shift (left Y u) F = a • F ↔ ∀ y, shift u (column F y) = a • column F y := by
  simp [funext_iff,Prod.forall,shift,left,column]
  exact forall_comm

omit [Fintype X] [Fintype Y] in
theorem right_eigen : shift (right X v) F = a • F ↔ ∀ x, shift v (row F x) = a • row F x := by
  simp [funext_iff,Prod.forall,shift,right,row]

omit [Fintype X] [Fintype Y] in
theorem left_apply (u : Label X) (F : X × Y → ℂ) (x : X) (y : Y) :
    shift (left Y u) F (x,y)=shift u (column F y) x := by simp [shift,left,column]

omit [Fintype X] [Fintype Y] in
theorem right_apply (v : Label Y) (F : X × Y → ℂ) (x : X) (y : Y) :
    shift (right X v) F (x,y)=shift v (row F x) y := by simp [shift,right,row]

omit [Fintype X] [Fintype Y] in
theorem shift_pair (u : Label X) (v : Label Y) (f : X → ℂ) (g : Y → ℂ) :
    shift (merge u v) (pair f g) = pair (shift u f) (shift v g) := by
  funext t
  simp [shift,merge,left,right,pair]
  ring

theorem label_nsmul (u : Label X) : Fintype.card X • u = 0 := by
  apply Prod.ext (show Fintype.card X • u.1=0 from card_nsmul_eq_zero)
  change Fintype.card X • u.2=0
  ext x : 1
  rw [AddChar.nsmul_apply,← AddChar.map_nsmul_eq_pow,card_nsmul_eq_zero,AddChar.map_zero_eq_one]
  rfl

end
end AbelPauli
#print axioms AbelPauli.unmerge
#print axioms AbelPauli.shift_pair
