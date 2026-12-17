import TriChart
open Finset Real
open scoped Classical
namespace Planar.Codes
noncomputable section
variable {R V A B C : Type} [Field R] [Fintype R]
  [AddCommGroup V] [Module R V] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

def size (X : Type) := log (Nat.card X)

theorem size_eq (X : Type) [Fintype X] : size X = dim X := by
  rw [size,Nat.card_eq_fintype_card,dim]

theorem size_prod (X Y : Type) [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] :
    size (X × Y) = size X + size Y := by
  unfold size
  rw [Nat.card_prod,Nat.cast_mul,log_mul]
  · exact_mod_cast (Nat.card_pos (α:=X)).ne'
  exact_mod_cast (Nat.card_pos (α:=Y)).ne'

theorem size_mono {X Y : Type} [Finite X] [Nonempty X] [Finite Y]
    (f : X → Y) (hf : Function.Injective f) : size X ≤ size Y :=
  log_le_log (by exact_mod_cast (Nat.card_pos (α:=X))) (by
    exact_mod_cast Nat.card_le_card_of_injective f hf)

def foot (a : V →ₗ[R] A) := size (LinearMap.range a)

def active (a : V →ₗ[R] A) (v : V) : Submodule R V :=
  if a v = 0 then ⊥ else LinearMap.ker a

def line (a : V →ₗ[R] A) (v : V) (t : R) : A := t • a v

omit [Fintype R] in
def cut (l : V →ₗ[R] R) (v : V) (hl : l v ≠ 0) : (LinearMap.ker l × R) ≃ V := by
  let g (x : LinearMap.ker l × R) := x.1.val+x.2 • v
  have image (x : LinearMap.ker l × R) : l (g x) = x.2*l v := by
    have h : l x.1.val = 0 := x.1.property
    simp [g,h]
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · rintro ⟨x,t⟩ ⟨y,s⟩ h
    have he := congrArg l h
    rw [image,image] at he
    have ht : t=s := mul_right_cancel₀ hl he
    subst s
    exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl
  · intro z
    let t := l z/l v
    have h : z-t • v ∈ LinearMap.ker l := by
      simp [LinearMap.mem_ker,t,div_mul_cancel₀ _ hl]
    exact ⟨(⟨_,h⟩,t),sub_add_cancel _ _⟩

omit [Fintype R] in
theorem cut_eq (l : V →ₗ[R] R) (v : V) (hl : l v ≠ 0) (x : LinearMap.ker l × R) :
    cut l v hl x = x.1.val+x.2 • v := rfl

theorem drop [Finite A] (l : V →ₗ[R] R) (v : V) (hl : l v ≠ 0) (a : V →ₗ[R] A)
    (ha : active a v ≤ LinearMap.ker l) :
    foot (a.domRestrict (LinearMap.ker l)) + fee (a v ≠ 0) (dim R) ≤ foot a := by
  let r := a.domRestrict (LinearMap.ker l)
  by_cases h : a v = 0
  · rw [fee,if_neg (not_not.mpr h),add_zero]
    have hsub : LinearMap.range r ≤ LinearMap.range a := by
      rintro _ ⟨x,rfl⟩
      exact ⟨x.val,rfl⟩
    exact size_mono (Submodule.inclusion hsub) (Submodule.inclusion_injective _)
  rw [active,if_neg h] at ha
  rw [fee,if_pos h,← size_eq,foot,foot,← size_prod]
  let f (x : LinearMap.range r × R) : LinearMap.range a :=
    ⟨x.1.val+x.2 • a v, by
      obtain ⟨y,e⟩ := x.1.property
      exact ⟨y.val+x.2 • v,by rw [map_add,map_smul]; exact congrArg (· + x.2 • a v) e⟩⟩
  apply size_mono f
  rintro ⟨⟨_,⟨x,rfl⟩⟩,t⟩ ⟨⟨_,⟨y,rfl⟩⟩,s⟩ hxy
  have e : a x.val+t • a v=a y.val+s • a v := congrArg Subtype.val hxy
  have hker : x.val+t • v-(y.val+s • v) ∈ LinearMap.ker a := by
    rw [LinearMap.mem_ker,map_sub,map_add,map_add,map_smul,map_smul,e,sub_self]
  have lx : l x.val = 0 := x.property
  have ly : l y.val = 0 := y.property
  have he : l (x.val+t • v-(y.val+s • v)) = 0 := ha hker
  simp only [map_sub,map_add,map_smul,lx,ly,zero_add,smul_eq_mul,sub_eq_zero] at he
  have ht := mul_right_cancel₀ hl he
  subst s
  exact Prod.ext (Subtype.ext (add_right_cancel e)) rfl

variable {u : Corner} [Fintype A] [Fintype B] [Fintype C]

theorem by_line (P : ThreeChart u) (v : V) (a : V →ₗ[R] A) (b : V →ₗ[R] B)
    (c : V →ₗ[R] C) :
    P.val (emit (line a v) (line b v) (line c v)) ≤ exp (u.charge
      (fee (a v ≠ 0) (dim R)) (fee (b v ≠ 0) (dim R)) (fee (c v ≠ 0) (dim R))) := by
  apply P.diagonal
  all_goals
    intro h i j
    simp [line,not_not.mp h]

set_option maxHeartbeats 750000 in
theorem peeled [Fintype V] (P : ThreeChart u) (a : V →ₗ[R] A) (b : V →ₗ[R] B)
    (c : V →ₗ[R] C) (v : V) (l : V →ₗ[R] R) (hl : l v ≠ 0)
    (hk : active a v ⊔ active b v ⊔ active c v ≤ LinearMap.ker l)
    [Fintype (LinearMap.ker l)]
    (ih : P.val (emit (a.domRestrict (LinearMap.ker l)) (b.domRestrict (LinearMap.ker l))
      (c.domRestrict (LinearMap.ker l))) ≤ exp (u.charge
      (foot (a.domRestrict (LinearMap.ker l))) (foot (b.domRestrict (LinearMap.ker l)))
      (foot (c.domRestrict (LinearMap.ker l))))) :
    P.val (emit a b c) ≤ exp (u.charge (foot a) (foot b) (foot c)) := by
  let L := LinearMap.ker l
  have eq : emit (fun x : L × R => a.domRestrict L x.1+line a v x.2)
      (fun x => b.domRestrict L x.1+line b v x.2)
      (fun x => c.domRestrict L x.1+line c v x.2) = emit a b c := by
    apply emit_equiv (cut l v hl)
    all_goals intro i; rw [cut_eq,map_add,map_smul]; rfl
  rw [← eq]
  apply (P.merge (a.domRestrict L) (b.domRestrict L) (c.domRestrict L)
    (line a v) (line b v) (line c v)).trans
  apply (mul_le_mul ih (by_line P v a b c) (P.pos _) (exp_pos _).le).trans
  rw [← exp_add,Corner.charge_add]
  rw [sup_le_iff,sup_le_iff] at hk
  exact exp_le_exp.mpr (u.inc (drop l v hl a hk.1.1) (drop l v hl b hk.1.2)
    (drop l v hl c hk.2))
end
end Planar.Codes
#print axioms Planar.Codes.peeled
