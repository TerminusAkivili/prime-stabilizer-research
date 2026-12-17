import AbelBellRead
import AbelCycle
import AbelPower
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
variable {A : Op X Y} {B : Op Y Z} {u a : Label X} {v b : Label Y} {w : Label Z}

variable {T : Type} [AddCommGroup T] [Fintype T] {J : Type} [Fintype J]
    {p : ℕ} {ok : Op X T → Prop} {a : (X → ℂ) → ℝ}

omit [Fintype X] in
theorem Elementary.labels (x : Elementary p X) : Elementary p (Label X) :=
  fun u => Prod.ext (x u.1) (char_power x _)

theorem Elementary.move (x : Elementary p X) (L : Clifford X Y) :
    Elementary p Y := by
  intro y
  obtain ⟨u,e⟩ := L.lab.surjective (y,0)
  have k : p • (y,(0:Dual Y))=0 := by rw [← e,← map_nsmul,x.labels _,map_zero]
  exact congrArg Prod.fst k

theorem Elementary.equiv [Fact p.Prime] (x : Elementary p X) (y : Elementary p Y)
    (e : Fintype.card X=Fintype.card Y) : Nonempty (X ≃+ Y) := by
  letI := AddCommGroup.zmodModule (n:=p) (G:=X) x
  letI := AddCommGroup.zmodModule (n:=p) (G:=Y) y
  rw [Module.card_eq_pow_finrank (K:=ZMod p) (V:=X),
    Module.card_eq_pow_finrank (K:=ZMod p) (V:=Y),ZMod.card] at e
  obtain ⟨t⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    ((Nat.pow_right_inj (Fact.out : p.Prime).one_lt).mp e)
  exact ⟨t.toAddEquiv⟩

theorem Live.post (l : Live A) (q : Safe B) (C : Op Z Y) (e : C.comp (B.comp A)=A) :
    Live (B.comp A) ∧ checks (B.comp A)=checks A := by
  have n : B.comp A≠0 := fun z => l.ne (e.symm.trans (by rw [z];simp))
  exact ⟨⟨q.comp l.safe,n⟩,le_antisymm ((checks_le (B.comp A) C).trans (by rw [e]))
    (checks_le A B)⟩

theorem Live.turn (l : Live A) (E : Clifford Y Z) :
    Live (E.map.toLinearMap.comp A) ∧ checks (E.map.toLinearMap.comp A)=checks A :=
  l.post E.safe E.map.symm.toLinearMap (by ext; simp)

theorem Live.decode (l : Live A) (h : v ∈ locks A) (a : Axis v) :
    ∃ x, Live ((a.decode x).comp A) ∧ checks ((a.decode x).comp A)=checks A := by
  have t : links a.tr.map.toLinearMap v (a.tr.lab v) := link_iff.mpr (a.tr.act v)
  obtain ⟨c,_,m⟩ := link_iff.mp ((lock_iff.mp h).comp t)
  have k (f : X → ℂ) (y : a.Y) (n : a.tr.map (A f) y≠0) : (a.tr.lab v).2 y=c := by
    apply mul_right_cancel₀ n
    simpa [shift_zero,shift,show (a.tr.lab v).1=0 from a.clock] using congrFun (m f) y
  obtain ⟨g,ng⟩ : ∃ g,A g≠0 := by by_contra! z;exact l.ne (LinearMap.ext z)
  obtain ⟨x,nx⟩ := Function.ne_iff.mp (a.tr.ne ng)
  refine ⟨x,l.post (a.decode_safe x) (a.encode x) ?_⟩
  apply LinearMap.ext;intro f
  change a.tr.map.symm (push a.site.subtype x (pull a.site.subtype x (a.tr.map (A f)))) = A f
  apply a.tr.map.injective
  rw [LinearEquiv.apply_symm_apply]
  funext y
  rw [clock_piece,k g x nx]
  split
  · rfl
  · rename_i e;exact (not_not.mp (mt (k f y) e)).symm

end
end AbelPauli
#print axioms AbelPauli.Live.decode
#print axioms AbelPauli.Elementary.equiv
