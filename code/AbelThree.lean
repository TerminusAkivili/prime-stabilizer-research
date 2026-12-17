import AbelDistinct
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

omit [Fintype X] in
theorem cancel_shift {u : Label X} {c a : ℂ} (hc : c ≠ 0) :
    shift u (c • f) = a • (c • f) ↔ shift u f = a • f := by
  rw [shift_scale,smul_comm a]
  exact (smul_right_injective _ hc).eq_iff

omit [Fintype X] [Fintype Y] [AddCommGroup X] in
theorem row_move {F : X × Y → ℂ} (h : ∃ a b, F = pair a b)
    (x y : X) (hn : row F x ≠ 0) {u : Label Y} {a : ℂ}
    (t : shift u (row F x)=a • row F x) : shift u (row F y)=a • row F y := by
  obtain ⟨s,b,rfl⟩ := h
  change shift u (s x • b) = a • s x • b at t
  have k : s x≠0 := fun e => hn (show s x • b=0 by rw [e,zero_smul])
  change shift u (s y • b) = a • s y • b
  rw [shift_scale,(cancel_shift k).mp t,smul_comm]

omit [Fintype X] [Fintype Z] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] in
theorem row_cut {F : X × Y × Z → ℂ} {x : X} {a : Y → ℂ} {b : Z → ℂ}
    (e : row F x = pair a b) (r : Y → ℂ) :
    row (cut r (fun t : Y × X × Z => F (t.2.1,t.1,t.2.2))) x = bracket r a • b := by
  funext z
  have k (y : Y) : F (x,y,z) = a y*b z := congrFun e (y,z)
  simp [row,cut,column,bracket,k,sum_mul,mul_assoc]

theorem Critical.triple {F : X × Y × Z → ℂ} (h : Critical F)
    (p : (Fintype.card X).Prime) (q : (Fintype.card Y).Prime) (r : 1 < Fintype.card Z)
    (cp : (Fintype.card X).Coprime (Fintype.card Z))
    (cq : (Fintype.card Y).Coprime (Fintype.card Z)) : False := by
  have slice (x : X) (ne : row F x≠0) := (coprime_split cq).factor (h.test.row p x ne)
  obtain ⟨⟨x,y,z⟩,k⟩ := Function.ne_iff.mp h.nonzero
  obtain ⟨a,b,ha,hb,e⟩ := slice x (fun t => k (congrFun t (y,z)))
  obtain ⟨u,⟨v,_,t⟩,un⟩ := hb.has_label r
  let E : (X × Y × Z) ≃+ Y × X × Z :=
    AddEquiv.prodAssoc.symm.trans ((AddEquiv.prodCongr AddEquiv.prodComm
      (AddEquiv.refl Z)).trans AddEquiv.prodAssoc)
  have s : Critical (fun t : Y × X × Z => F (t.2.1,t.1,t.2.2)) := h.relabel E
  have modesF : right X (right Y u) ∈ modes F := by
    apply eigen_mem h.nonzero (a:=v)
    apply right_eigen.mpr
    intro w
    by_cases hn : row F w=0
    · rw [hn,smul_zero];exact (op _).map_zero
    obtain ⟨c,d,hc,hd,i⟩ := slice w hn
    obtain ⟨l,hl,la,lc⟩ := common_bra q ha hc
    let G := cut l (fun t : Y × X × Z => F (t.2.1,t.1,t.2.2))
    have nx : row G x≠0 := by rw [show row G x=_ from row_cut e l]; exact smul_ne_zero la hb.1
    have ng : G≠0 := fun j => nx (congrArg (fun m => row m x) j)
    obtain ⟨a',b',_,_,eg⟩ := (coprime_split cp).factor (s.test.cut q hl ng)
    have mm := row_move ⟨a',b',eg⟩ x w nx (u:=u) (a:=v)
    rw [show row G x=_ from row_cut e l,show row G w=_ from row_cut i l,cancel_shift la,
      cancel_shift lc] at mm
    rw [i]
    exact right_pair u v (mm t)
  have m := h.free _ modesF
  exact un (right_inj Y Z ((right_inj X (Y × Z) (m.trans (map_zero _).symm)).trans (map_zero _).symm))

end
end AbelPauli
#print axioms AbelPauli.Critical.triple
