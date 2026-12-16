import SecondDifference
open PrimeFourier Chirp Finset

namespace AffinePhase
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {V : Type} [AddCommGroup V] [Module (ZMod p) V]

def Stabilizer (p : ℕ) [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (f : V → ℂ) : Prop := ∃ (o : V) (L : Submodule (ZMod p) V) (q : L → (ZMod p)),
    f o ≠ 0 ∧ (∀ x, f (o+x) ≠ 0 ↔ x ∈ L) ∧
    (∀ x : L, f (o+x.val) = f o * ZMod.stdAddChar (q x)) ∧ Quadratic q

def line (f : V → ℂ) (x y : V) (t : (ZMod p)) := f (x+t • y)
def plane (f : V → ℂ) (o u h : V) (a b r : (ZMod p)) :=
  ∑ t : (ZMod p), ZMod.stdAddChar (-(a*t^2+b*t))*f (o + r • u + t • h)

abbrev Tests (p : ℕ) (V : Type) := (V × V) ⊕ (V × V × V × (ZMod p) × (ZMod p))

def project (f : V → ℂ) : Tests p V → (ZMod p) → ℂ
  | .inl (x,y) => line f x y
  | .inr (o,u,h,a,b) => plane f o u h a b

variable (odd : (2:(ZMod p)) ≠ 0) (f : V → ℂ)
variable (bad : ∀ i : Tests p V, ¬Magic ZMod.stdAddChar (project f i))
include odd bad

theorem restriction (x y : V) (hx : f x ≠ 0) (hy : f (x+y) ≠ 0) :
    ∃ a b : (ZMod p), ∀ t : (ZMod p), f (x+t • y) = f x * ZMod.stdAddChar (a*t^2+b*t) := by
  simpa [line] using on_line odd (line f x y)
    (by simpa [line]) (by simpa [line]) (bad (.inl (x,y)))

theorem affine_support (o : V) (ho : f o ≠ 0) :
    ∃ L : Submodule (ZMod p) V, ∀ x, f (o+x) ≠ 0 ↔ x ∈ L := by
  have closed (x y : V) (hx : f x ≠ 0) (hy : f (x+y) ≠ 0) (t : (ZMod p)) :
      f (x+t • y) ≠ 0 := by
    obtain ⟨a,b,e⟩ := restriction odd f bad x y hx hy
    rw [e]
    exact mul_ne_zero hx (char_ne _ _)
  refine ⟨{ carrier := {x | f (o+x) ≠ 0}
            zero_mem' := by simpa
            smul_mem' := fun t x hx => closed o x ho hx t
            add_mem' := ?_ },fun _ => Iff.rfl⟩
  intro x y hx hy
  have hm := closed (o+x) (y-x) hx (by rw [add_assoc,add_sub_cancel]; exact hy) ((2:(ZMod p))⁻¹)
  have e : (o+x)+(2:(ZMod p))⁻¹ • (y-x) = o + (2:(ZMod p))⁻¹ • (x+y) := by
    rw [add_assoc]
    congr 1
    apply smul_right_injective V odd
    dsimp only
    rw [smul_add (2:ZMod p),smul_inv_smul₀ odd,two_smul,smul_inv_smul₀ odd]
    abel
  rw [e] at hm
  have v := closed o _ ho hm (2:(ZMod p))
  rw [smul_inv_smul₀ odd] at v
  exact v

theorem write_phase (o : V) (ho : f o ≠ 0) (L : Submodule (ZMod p) V)
    (hs : ∀ x, f (o+x) ≠ 0 ↔ x ∈ L) :
    ∃ q : L → (ZMod p), ∀ x : L, f (o+x.val) = f o * ZMod.stdAddChar (q x) := by
  have ok (x : L) : ∃ d : (ZMod p), f (o+x.val)=f o*ZMod.stdAddChar d := by
    obtain ⟨a,b,e⟩ := restriction odd f bad o x.val ho ((hs _).mpr x.property)
    exact ⟨a+b,by simpa using e 1⟩
  exact Classical.axiomOfChoice ok

theorem row (o : V) (L : Submodule (ZMod p) V)
    (hs : ∀ x, f (o+x) ≠ 0 ↔ x ∈ L)
    (x h : L) : ∃ a b : (ZMod p), ∀ t : (ZMod p),
    f (o+x.val+t • h.val)=f (o+x.val)*ZMod.stdAddChar (a*t^2+b*t) := by
  apply restriction odd f bad
  · exact (hs _).mpr x.property
  · rw [add_assoc]
    exact (hs _).mpr (L.add_mem x.property h.property)

omit bad odd in
theorem sum_row (o u h : V) (a b c d : (ZMod p))
    (hr : ∀ t : (ZMod p), f (o+u+t • h)=f (o+u)*ZMod.stdAddChar (c*t^2+d*t)) :
    plane f o u h a b 1 = f (o+u) *
      ∑ t, ZMod.stdAddChar ((c-a)*t^2+(d-b)*t) := by
  simp only [plane,one_smul,hr,mul_sum]
  apply sum_congr rfl
  intro t _
  rw [mul_left_comm,← AddChar.map_add_eq_mul]
  congr 2
  ring


theorem common_lead (o : V) (ho : f o ≠ 0) (L : Submodule (ZMod p) V)
    (hs : ∀ x, f (o+x) ≠ 0 ↔ x ∈ L)
    (q : L → (ZMod p)) (hq : ∀ x : L, f (o+x.val)=f o*ZMod.stdAddChar (q x)) (h : L) :
    ∃ a : (ZMod p), ∀ x : L, ∃ b : (ZMod p), ∀ t : (ZMod p), q (x+t • h)=q x+(a*t^2+b*t) := by
  obtain ⟨a,b,hr⟩ := row odd f bad o L hs 0 h
  simp only [Submodule.coe_zero,add_zero] at hr
  refine ⟨a,fun x => ?_⟩
  obtain ⟨c,d,he⟩ := row odd f bad o L hs x h
  have eq : c-a = 0 := by
    refine equal_lead odd (plane f o x.val h.val a b) (f o) (f (o+x.val)) ho
      (by rw [hq,norm_mul,AddChar.norm_apply,mul_one]) ?_ _ _
      (sum_row f o x.val h.val a b c d he) (bad (.inr (o,x.val,h.val,a,b)))
    have e := sum_row f o 0 h.val a b a b (by simpa using hr)
    simpa [plane,ZMod.card] using e
  rw [sub_eq_zero.mp eq] at he
  refine ⟨d,fun t => ?_⟩
  apply ZMod.injective_stdAddChar
  apply mul_left_cancel₀ ho
  rw [← hq,AddChar.map_add_eq_mul,← mul_assoc,← hq,Submodule.coe_add,
    Submodule.coe_smul_of_tower,← add_assoc,he]

theorem forced_quadratic (o : V) (ho : f o ≠ 0) (L : Submodule (ZMod p) V)
    (hs : ∀ x, f (o+x) ≠ 0 ↔ x ∈ L)
    (q : L → (ZMod p)) (hq : ∀ x : L, f (o+x.val)=f o*ZMod.stdAddChar (q x)) :
    Quadratic q := by
  apply quadratic_of_second odd
  intro x h
  obtain ⟨a,r⟩ := common_lead odd f bad o ho L hs q hq h
  have e (y : L) : q (y+h)+q (y-h)-2*q y = 2*a := by
    obtain ⟨b,v⟩ := r y
    have v1 := v 1
    have v2 := v (-1)
    rw [one_smul] at v1
    rw [neg_smul,one_smul,← sub_eq_add_neg] at v2
    rw [v1,v2]
    ring
  rw [e]
  simpa using (e 0).symm

omit bad in
theorem reduce_block (hn : f ≠ 0) (hm : ¬Stabilizer p f) :
    ∃ i : Tests p V, Magic ZMod.stdAddChar (project f i) := by
  by_contra! h
  obtain ⟨o,ho⟩ : ∃ o : V, f o ≠ 0 := by
    by_contra! he
    exact hn (funext he)
  obtain ⟨L,hs⟩ := affine_support odd f h o ho
  obtain ⟨q,hq⟩ := write_phase odd f h o ho L hs
  exact hm ⟨o,L,q,ho,hs,hq,forced_quadratic odd f h o ho L hs q hq⟩

end
end AffinePhase

