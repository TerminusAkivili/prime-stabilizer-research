import AbelContract
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
open Real Postselect
open Fidelity (joint power)
variable {L I : Type} [Fintype I] [Fintype L] {d n k p : ℕ} {a b γ : ℝ}

def swapHead (X Y Z : Type) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] :
    X × Y × Z ≃+ Y × X × Z where
  toFun t := (t.2.1,t.1,t.2.2)
  invFun t := (t.2.1,t.1,t.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def splitHead (X : Type) [AddCommGroup X] (n : ℕ) :
    (Fin (n+1) → X) ≃+ X × (Fin n → X) :=
  { (Fin.consEquiv (fun _ => X)).symm with map_add' := fun _ _ => rfl }

def Exhibits (p : ℕ) [Fact p.Prime] (n : ℕ) (f : X → ℂ) :=
  ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Fintype Y),
    ∃ (g : Y → ℂ) (e : Y × (Fin n → Triple p) ≃+ X),
      mass g=1 ∧ (Fintype.card Y).Coprime p ∧
        ∀ t,f (e t)=pair g (copies n (Planar.cubicUnit p)) t

def Bundle (d n : ℕ) (f : X → ℂ) :=
  ∃ m : Divisor d → ℕ, (∑ i,m i)=n ∧ ∀ i, Exhibits i.val (m i) f

variable [Fact p.Prime]

omit [Fintype X] in
theorem Exhibits.next (h : Exhibits p n f) :
    Exhibits p (n+1) (pair (Planar.cubicUnit p) f) := by
  obtain ⟨Y,_,_,g,e,hg,co,t⟩ := h
  let v := Planar.cubicUnit p
  let T := Triple p
  let k := ((AddEquiv.prodCongr (AddEquiv.refl Y) (splitHead T n)).trans
    (swapHead Y T (Fin n → T))).trans (AddEquiv.prodCongr (AddEquiv.refl T) e)
  refine ⟨Y,‹AddCommGroup Y›,‹Fintype Y›,g,k,hg,co,?_⟩
  rintro ⟨y,x⟩
  change v (x 0) * f (e (y, fun i => x i.succ)) = g y * copies (n+1) v x
  rw [t,copies,Fin.prod_univ_succ]
  change v (x 0) * (g y * copies n v (fun i => x i.succ)) =
    g y*(v (x 0) * copies n v (fun i => x i.succ))
  exact mul_left_comm _ _ _

theorem triple_coprime {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : q≠p) :
    (Fintype.card (Triple q)).Coprime p := by
  have t := (Nat.coprime_primes (Fact.out : q.Prime) (Fact.out : p.Prime)).mpr h
  simp only [Triple,Fintype.card_prod,ZMod.card]
  exact t.mul_left (t.mul_left t)

omit [Fintype X] in
theorem Exhibits.other (h : Exhibits p n f) {q : ℕ} [Fact q.Prime] (ne : q≠p) :
    Exhibits p n (pair (Planar.cubicUnit q) f) := by
  obtain ⟨Y,_,_,g,e,hg,co,t⟩ := h
  let v := Planar.cubicUnit q
  let k := AddEquiv.prodAssoc.trans (AddEquiv.prodCongr (AddEquiv.refl (Triple q)) e)
  refine ⟨Triple q × Y,inferInstance,inferInstance,pair v g,k,?_,?_,?_⟩
  · rw [mass_pair,Planar.unit_cubic,hg,mul_one]
  · rw [Fintype.card_prod];exact (triple_coprime ne).mul_left co
  rintro ⟨⟨z,y⟩,x⟩
  change v z*f (e (y,x)) = (v z*g y)*copies n (Planar.cubicUnit p) x
  rw [t,mul_assoc];rfl

theorem Bundle.empty (d : ℕ) : Bundle d 0 (1 : Unit → ℂ) := by
  refine ⟨fun _ => 0,by simp,fun i => ?_⟩
  exact ⟨Unit,inferInstance,inferInstance,1,AddEquiv.prodUnique,by simp [mass],
    by simp,fun _ => by simp [pair,copies]⟩

omit [Fintype X] in
theorem Bundle.more (h : Bundle d n f) (q : Divisor d) :
    Bundle d (n+1) (pair (Planar.cubicUnit q.val) f) := by
  obtain ⟨m,rfl,e⟩ := h
  refine ⟨fun i => m i+(if i=q then 1 else 0),by rw [sum_add_distrib];simp,?_⟩
  intro i
  change Exhibits i.val (m i+(if i=q then 1 else 0)) _
  by_cases z : i=q
  · subst i;rw [if_pos rfl];exact (e _).next
  rw [if_neg z,add_zero]
  exact (e _).other (fun eq => z (Subtype.ext eq.symm))

end
end AbelPauli
#print axioms AbelPauli.Exhibits.next
#print axioms AbelPauli.Bundle.more
