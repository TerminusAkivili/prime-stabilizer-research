import BinaryTriple
open Finset RankTransfer AbelPauli ComplexConjugate
open scoped Classical BigOperators
namespace Binary
noncomputable section
local notation "B" => ZMod 2
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod 2) ℂ)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z] {f g : X → ℂ}
open Planar Real
variable {u : Planar.Corner} {T : Tri X Y Z}

def splitLabel (read : X →+ Y) (write : Y →+ X) : modes f →+ Label Y where
  toFun t := (read t.val.1,t.val.2.compAddMonoidHom write)
  map_zero' := Prod.ext read.map_zero rfl
  map_add' _ _ := Prod.ext (read.map_add _ _) rfl

def px (T : Tri X Y Z) := splitLabel (f:=T) (AddMonoidHom.fst _ _) (AddMonoidHom.inl _ _)
def py (T : Tri X Y Z) := splitLabel (f:=T)
  ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
  ((AddMonoidHom.inr _ _).comp (AddMonoidHom.inl _ _))
def pz (T : Tri X Y Z) := splitLabel (f:=T)
  ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _))
  ((AddMonoidHom.inr _ _).comp (AddMonoidHom.inr _ _))

def entry (t : Label X) (x : X×X) := if t.1=x.1 then t.2 x.2 else 0

def doubled (T : Tri X Y Z) : Tri (X×X) (Y×Y) (Z×Z) :=
  fun v => signal T (v.1.1,v.2.1.1,v.2.2.1) (v.1.2,v.2.1.2,v.2.2.2)

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem pieces (q : Dual (X×Y×Z)) (x : X) (y : Y) (z : Z) :
    q (x,y,z)=q (x,0,0)*q (0,y,0)*q (0,0,z) := by
  rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul];simp

theorem expansion (T : Tri X Y Z) :
    doubled T=spread (entry ∘ px T) (entry ∘ py T) (entry ∘ pz T) := by
  funext ⟨x,y,z⟩
  unfold doubled signal spread
  apply sum_congr rfl
  intro t _
  change (@ite ℂ (t.val.1=(x.1,y.1,z.1)) (Classical.propDecidable _) (t.val.2 (x.2,y.2,z.2)) 0)=
    (if t.val.1.1=x.1 then t.val.2 (x.2,0,0) else 0)*
    (if t.val.1.2.1=y.1 then t.val.2 (0,y.2,0) else 0)*
    (if t.val.1.2.2=z.1 then t.val.2 (0,0,z.2) else 0)
  rw [pieces]
  simp only [Prod.ext_iff,ite_mul,zero_mul,mul_ite,mul_zero]
  split_ifs <;> first | rfl | tauto

omit [Fintype X] in
theorem label_two [Module (ZMod 2) X] (t : Label X) : (2:ℕ) • t=0 :=
  Prod.ext (p_torsion 2 t.1) (char_power (p_torsion 2) t.2)

theorem label_dim (X : Type) [AddCommGroup X] [Fintype X] :
    dim (Label X)=dim X+dim X := by
  rw [dim_prod]
  simp [dim,Dual,AddChar.card_eq]

end
end Binary
#print axioms Binary.expansion
#print axioms Binary.label_two
#print axioms Binary.label_dim
