import Concentration
open AffinePhase PrimeFourier

namespace PauliLine
noncomputable section
variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

/-- With shift u and clock l, use an eigenvalue c in the coordinate
    convention below. We work with rays, so no normalization is required. -/
def Mode (v : V → ℂ) (u : V) (l : V →ₗ[ZMod p] ZMod p) (c : ℂ) :=
  ∀ x, v (x+u) = c * ZMod.stdAddChar (l x) * v x

def Joint (p : ℕ) [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (f g : V → ℂ) := ∀ u (l : V →ₗ[ZMod p] ZMod p) c, c ≠ 0 → Mode f u l c → Mode g u l c

def Ray (p : ℕ) [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (f : V → ℂ) := f ≠ 0 ∧ ∀ g, Joint p f g → ∃ a : ℂ, g = a • f

variable (p) in
def shifts (f : V → ℂ) : Submodule (ZMod p) V := by
  let S : Set V := {u | ∃ (l : V →ₗ[ZMod p] ZMod p) (c : ℂ), c ≠ 0 ∧ Mode f u l c}
  have zero : (0:V) ∈ S := ⟨0,1,one_ne_zero,by intro x; simp⟩
  have add {u v} (hu : u ∈ S) (hv : v ∈ S) : u+v ∈ S := by
    obtain ⟨l,c,hc,e⟩ := hu
    obtain ⟨r,d,hd,t⟩ := hv
    refine ⟨l+r,c*d*ZMod.stdAddChar (r u),
      mul_ne_zero (mul_ne_zero hc hd) (char_ne _ _),?_⟩
    intro x
    rw [← add_assoc,t (x+u),e x,map_add,LinearMap.add_apply,AddChar.map_add_eq_mul,
      AddChar.map_add_eq_mul]
    ring
  exact { carrier := S
          zero_mem' := zero
          add_mem' := add
          smul_mem' := by
            intro a u hu
            have h (j : ℕ) : (j:ZMod p) • u ∈ S := by
              induction j with
              | zero => simpa using zero
              | succ j ih => simpa [add_smul] using add ih hu
            simpa [ZMod.natCast_zmod_val] using h a.val }

theorem orbit {f : V → ℂ} (ray : Ray p f) (o : V) (ho : f o ≠ 0) :
    ∀ x, f (o+x) ≠ 0 ↔ x ∈ shifts p f := by
  classical
  let L := shifts p f
  let g (x : V) := if x-o ∈ L then f x else 0
  have joint : Joint p f g := by
    intro u l c hc h x
    have hu : u ∈ L := ⟨l,c,hc,h⟩
    have eq : x+u-o ∈ L ↔ x-o ∈ L := by
      rw [show x+u-o=x-o+u by abel]
      exact L.add_mem_iff_left hu
    simp [g,eq,h x]
  obtain ⟨a,ha⟩ := ray.2 g joint
  have val : a=1 := by
    have b := congrFun ha o
    simp [g] at b
    exact mul_right_cancel₀ ho (b.symm.trans (one_mul _).symm)
  have ge : g=f := ha.trans (by rw [val,one_smul])
  intro x
  constructor
  · intro hx
    by_contra no
    apply hx
    rw [← ge]
    simp [g,show o+x-o=x by abel,show x ∉ L from no]
  · rintro ⟨l,c,hc,e⟩
    rw [e o]
    exact mul_ne_zero (mul_ne_zero hc (char_ne _ _)) ho


theorem phase (odd : (2 : ZMod p) ≠ 0) {f : V → ℂ}
    (o : V) (ho : f o ≠ 0) (u : shifts p f) :
    ∃ r : ZMod p, f (o+u.val) = f o * ZMod.stdAddChar r := by
  obtain ⟨l,c,hc,e⟩ := u.property
  let g (t : ZMod p) := f (o+t • u.val)
  have a : g 0 ≠ 0 := by simpa [g] using ho
  have b : g 1 ≠ 0 := by
    simp only [g,one_smul,e o]
    exact mul_ne_zero (mul_ne_zero hc (char_ne _ _)) ho
  have bad : ¬Chirp.Magic ZMod.stdAddChar g := by
    intro hm
    apply hm.2 1 (l u.val) (by simp) (c*ZMod.stdAddChar (l o))
    intro y
    simp only [g,add_smul,one_smul,← add_assoc,e (o+y • u.val),map_add,map_smul,
      smul_eq_mul,AddChar.map_add_eq_mul]
    ring
  obtain ⟨a',b',h⟩ := on_line odd g a b bad
  exact ⟨a'+b',by simpa [g] using h 1⟩

theorem of_ray (odd : (2 : ZMod p) ≠ 0) {f : V → ℂ}
    (ray : Ray p f) : Stabilizer p f := by
  obtain ⟨o,ho⟩ := Function.ne_iff.mp ray.1
  change f o ≠ 0 at ho
  let L := shifts p f
  choose q eq using phase odd o ho
  refine ⟨o,L,q,ho,orbit ray o ho,eq,quadratic_of_second odd q ?_⟩
  intro x d
  obtain ⟨l,c,_,e⟩ := d.property
  have step (y : L) : q (y+d) = q d + l y.val + q y := by
    apply ZMod.injective_stdAddChar
    apply mul_left_cancel₀ ho
    rw [← eq,Submodule.coe_add,← add_assoc,e (o+y.val),map_add,
      AddChar.map_add_eq_mul,eq y,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
    have rel : f o * ZMod.stdAddChar (q d) = c * ZMod.stdAddChar (l o) * f o :=
      (eq d).symm.trans (e o)
    linear_combination -(ZMod.stdAddChar (l y.val)*ZMod.stdAddChar (q y))*rel
  have h := step (x-d)
  have k := step (-d)
  simp only [sub_add_cancel,neg_add_cancel,Submodule.coe_sub,Submodule.coe_neg,
    map_sub,map_neg] at h k
  have j := step 0
  simp at j
  linear_combination (step x) - h + k + j


theorem supported {f g : V → ℂ} (o : V) (L : Submodule (ZMod p) V)
    (supp : ∀ x, f (o+x) ≠ 0 ↔ x ∈ L) (joint : Joint p f g)
    (x : V) (hx : x ∉ L) : g (o+x) = 0 := by
  obtain ⟨l,hl,hker⟩ := Submodule.exists_le_ker_of_notMem hx
  have test : Mode f 0 l (ZMod.stdAddChar (-l o)) := by
    intro y
    rw [add_zero,← AddChar.map_add_eq_mul]
    by_cases he : f y=0
    · simp [he]
    have ly : l (y-o) = 0 := hker ((supp _).mp (by simpa using he))
    rw [map_sub,sub_eq_zero] at ly
    simp [ly]
  have e := joint _ _ _ (char_ne _ _) test (o+x)
  rw [add_zero,← AddChar.map_add_eq_mul,map_add l,neg_add_cancel_left] at e
  by_contra hn
  have h := mul_right_cancel₀ hn ((one_mul _).trans e)
  exact hl (ZMod.injective_stdAddChar (h.symm.trans (AddChar.map_zero_eq_one _).symm))

theorem all_shifts {f : V → ℂ} (o : V) (L : Submodule (ZMod p) V)
    (q : L → ZMod p) (supp : ∀ x, f (o+x) ≠ 0 ↔ x ∈ L)
    (eq : ∀ x : L, f (o+x.val) = f o * ZMod.stdAddChar (q x))
    (hq : Quadratic q) (d : L) : d.val ∈ shifts p f := by
  obtain ⟨B,t,e⟩ := hq
  let s := primeLinear (fun x : L => B x d + B d x) (by
    intros
    simp only [map_add,LinearMap.add_apply]
    ring)
  obtain ⟨l,hl⟩ := LinearMap.exists_extend s
  let r := q d - q 0 - l o
  refine ⟨l,ZMod.stdAddChar r,char_ne _ _,?_⟩
  intro y
  by_cases hy : y-o ∈ L
  · let x : L := ⟨y-o,hy⟩
    have ly : l x.val = B x d + B d x := LinearMap.congr_fun hl x
    have hx : y=o+x.val := by dsimp [x]; abel
    have h : q (x+d) = r + l (o+x.val) + q x := by
      rw [map_add,ly]
      dsimp [r]
      rw [e (x+d),e x,e d]
      simp only [map_add,LinearMap.add_apply]
      ring
    rw [hx,add_assoc,← Submodule.coe_add,eq,eq,h,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
    ring
  · have h1 : f y=0 := by simpa using not_not.mp (mt (supp _).mp hy)
    have hy' : y+d.val-o ∉ L := by
      rw [show y+d.val-o=y-o+d.val by abel,L.add_mem_iff_left d.property]
      exact hy
    have h2 : f (y+d.val)=0 := by simpa using not_not.mp (mt (supp _).mp hy')
    rw [h1,h2,mul_zero]

theorem to_ray {f : V → ℂ} (h : Stabilizer p f) : Ray p f := by
  obtain ⟨o,L,q,ho,supp,eq,hq⟩ := h
  refine ⟨fun he => ho (congrFun he o),?_⟩
  intro g joint
  refine ⟨g o/f o,?_⟩
  funext x
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases hx : x-o ∈ L
  · obtain ⟨l,c,hc,e⟩ := all_shifts o L q supp eq hq ⟨x-o,hx⟩
    have ht := joint _ _ _ hc e o
    have hf := e o
    simp only [add_sub_cancel] at ht hf
    rw [ht,hf]
    field_simp
  · have empty : f x = 0 := by simpa using not_not.mp (mt (supp _).mp hx)
    rw [empty,mul_zero]
    simpa using supported o L supp joint _ hx

theorem classification (odd : (2 : ZMod p) ≠ 0) (f : V → ℂ) :
    Ray p f ↔ Stabilizer p f := ⟨of_ray odd,to_ray⟩

end
end PauliLine
#print axioms PauliLine.classification
