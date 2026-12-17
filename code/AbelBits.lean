import AbelCross
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

theorem bits (x : Bit) : x=0 ∨ x=1 := by revert x;decide

def bitChar (a : ℂ) (e : a*a=1) : Dual Bit where
  toFun x := if x=0 then 1 else a
  map_zero_eq_one' := if_pos rfl
  map_add_eq_mul' x y := by
    rcases bits x with rfl|rfl <;> rcases bits y with rfl|rfl <;>
      simp [show (1:Bit)+1=0 by decide,e]

omit [AddCommGroup Y] [Fintype Y] in
theorem bit_cut (F : Bit × Y → ℂ) (s : ℂ) (e : s*s=1) :
    cut (fun x => bitChar s e x) F = row F 0+conj s • row F 1 := by
  funext y
  simp [cut,bracket,show (univ:Finset Bit)={0,1} by decide,bitChar,column,row]

omit [Fintype X] in
theorem bit_common {a b : ℂ} (hn : f≠0)
    {v : Label X} (e : shift v f=a • f) (t : shift v g=b • g)
    (hg : g≠0) (two : (2:ℕ) • v=0) : a^2=b^2 := by
  have k {j : X → ℂ} {w : ℂ} (hj : j≠0) (m : shift v j=w • j) : w^2=v.2 v.1 := by
    have s := pow_on (U:=op v) m 2
    rw [op_power,two,LinearMap.smul_apply,show op 0 j=j from shift_zero j,
      show Nat.choose 2 2=1 by decide,pow_one] at s
    exact scalar_unique hj s.symm
  exact (k hn e).trans (k hg t).symm

theorem Critical.two {F : Bit × Bit → ℂ} (h : Critical F) : False := by
  have p : (Fintype.card Bit).Prime := by rw [ZMod.card];decide
  have r := h.test.row p
  have transfer (u : Label Bit) (hu : u≠0) (c : Dual Bit) (a : ℂ)
      (t : ∀ x, c x • shift u (row F x)=a • row F x) : False := by
    have me : merge (0,c) u ∈ modes F := by
      apply eigen_mem h.nonzero (a:=a)
      funext ⟨x,y⟩
      simpa [merge,shift,left,right,row,mul_assoc] using congrFun (t x) y
    have he := h.free _ me
    apply hu
    have : right Bit u = -left Bit (0,c) := eq_neg_of_add_eq_zero_right he
    have fst : u.1 = 0 := by simpa [right,left] using congrArg (fun z : Label (Bit × Bit) => z.1.2) this
    have snd : u.2 = 0 := by
      apply DFunLike.ext
      intro y
      simpa [right,left] using congrArg (fun z : Label (Bit × Bit) => z.2 (0,y)) this
    exact Prod.ext fst snd
  have nz (x : Bit) : row F x≠0 := by
    intro eq
    obtain ⟨⟨y,z⟩,ne⟩ := Function.ne_iff.mp h.nonzero
    have ny : row F y≠0 := fun t => ne (congrFun t z)
    obtain ⟨u,⟨a,_,e⟩,hu⟩ := (r y ny).has_label p.one_lt
    apply transfer u hu 0 a
    intro w
    rw [AddChar.zero_apply,one_smul]
    by_cases k : w=y
    · exact k.symm ▸ e
    have l : w=x := by
      have t : y≠x := fun he => ny (he.symm ▸ eq)
      exact (show ∀ i j k : Bit, i≠j → j≠k → i=k by decide) _ _ _ k t
    rw [l,eq,smul_zero];exact (op _).map_zero
  obtain ⟨u,⟨a,ha,e⟩,hu⟩ := (r 0 (nz 0)).has_label p.one_lt
  have plus := h.test.cut p (ray_char (bitChar 1 (one_mul _)))
  have minus := h.test.cut p (ray_char (bitChar (-1) (by simp)))
  rw [bit_cut,map_one,one_smul] at plus
  rw [bit_cut,map_neg,map_one,neg_one_smul,← sub_eq_add_neg] at minus
  obtain ⟨b,hb,t⟩ := cross_mode (nz 0) e (r 1 (nz 1)) plus minus
  have k : a/b*(a/b)=1 := by
    rw [← sq,div_pow,bit_common (nz 0) e t (nz 1) (by simpa [Bit] using label_nsmul u),
      div_self (pow_ne_zero _ hb)]
  apply transfer u hu (bitChar _ k) a
  intro x
  rcases bits x with rfl|rfl
  · simp [e]
  simp [t,bitChar,smul_smul,hb]

end
end AbelPauli
#print axioms AbelPauli.Critical.two
