import AbelExec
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

def mirror (X : Type) [AddCommGroup X] : Label X ≃+ Label X where
  toFun u := (u.1,-u.2)
  invFun u := (u.1,-u.2)
  left_inv u := by simp
  right_inv u := by simp
  map_add' _ _ := by simp [add_comm]

def jointLabel (u : Label X) (v : Label Y) := merge (mirror X u) v

def links (A : Op X Y) (u : Label X) (v : Label Y) :=
  jointLabel u v ∈ modes (matrix A)

def checks (A : Op X Y) :=
  (modes (matrix A)).comap ((left Y).comp (mirror X).toAddMonoidHom)

def locks (A : Op X Y) := rhs (matrix A)

theorem check_iff : u ∈ checks A ↔ links A u 0 := by
  simp [checks,links,jointLabel,merge]

theorem lock_iff : v ∈ locks A ↔ links A 0 v := by
  simp [locks,rhs,links,jointLabel,merge]

omit [Fintype X] [Fintype Y] in
theorem joint_add (u a : Label X) (v b : Label Y) :
    jointLabel (u+a) (v+b)=jointLabel u v+jointLabel a b := by
  simp [jointLabel,merge]
  abel

omit [Fintype X] [Fintype Y] in
theorem joint_sub (u a : Label X) (v b : Label Y) :
    jointLabel (u-a) (v-b)=jointLabel u v-jointLabel a b := by
  simp [jointLabel,merge]
  abel

theorem links.add (p : links A u v) (q : links A a b) : links A (u+a) (v+b) := by
  rw [links,joint_add]
  exact (modes _).add_mem p q

theorem links.sub (p : links A u v) (q : links A a b) : links A (u-a) (v-b) := by
  rw [links,joint_sub]
  exact (modes _).sub_mem p q

theorem links.zero (A : Op X Y) : links A 0 0 := by simp [links,jointLabel,merge]

omit [Fintype X] [Fintype Y] in
theorem link_at (A : Op X Y) (u : Label X) (v : Label Y) (x : X) (y : Y) :
    shift (jointLabel u v) (matrix A) (x,y) =
    u.2 (-x) * shift v (A (point (x+u.1))) y := by
  simp [jointLabel,merge,mirror,matrix,shift,left,right,mul_assoc]

omit [Fintype X] in
theorem point_shift (u : Label X) (x : X) :
    shift u (point (x+u.1))=u.2 x • point x := by
  funext z
  by_cases h : x=z <;> simp [point,shift,h,Ne.symm]

omit [Fintype Y] in
theorem link_eigen (A : Op X Y) (u : Label X) (v : Label Y) (c : ℂ) :
    shift (jointLabel u v) (matrix A)=c • matrix A ↔
    ∀ f,shift v (A f)=c • A (shift u f) := by
  constructor
  · intro h
    have step (t : X) : shift v (A (point t))=c • A (shift u (point t)) := by
      obtain ⟨x,rfl⟩ := (Equiv.addRight u.1).surjective t
      change shift v (A (point (x+u.1)))=c • A (shift u (point (x+u.1)))
      rw [point_shift,map_smul,smul_comm c]
      funext y
      have z := congrFun h (x,y)
      rw [link_at] at z
      change _=u.2 x*(c*matrix A (x,y))
      rw [← show u.2 (-x)*shift v (A (point (x+u.1))) y = c*matrix A (x,y) from z,
        ← mul_assoc,mul_comm (u.2 x),back,one_mul]
    intro f
    rw [← delta_sum f,map_sum,shift_sum,shift_sum,map_sum,smul_sum]
    exact sum_congr rfl fun x _ => by simp only [shift_scale,map_smul,step];rw [smul_comm]
  · intro h
    funext t
    rcases t with ⟨x,y⟩
    rw [link_at,h,point_shift,map_smul,smul_comm c]
    simp only [Pi.smul_apply,smul_eq_mul,← mul_assoc,back,one_mul,matrix]

theorem link_iff :
    links A u v ↔ ∃ c : ℂ,c≠0 ∧ ∀ f,shift v (A f)=c • A (shift u f) := by
  change (∃ c : ℂ,c≠0 ∧ shift (jointLabel u v) (matrix A)=c • matrix A) ↔ _
  simp only [link_eigen]

theorem links.comp (p : links A u v) (q : links B v w) : links (B.comp A) u w := by
  obtain ⟨a,ha,e⟩ := link_iff.mp p
  obtain ⟨b,hb,t⟩ := link_iff.mp q
  refine link_iff.mpr ⟨b*a,mul_ne_zero hb ha,fun f => ?_⟩
  simp only [LinearMap.comp_apply,e,t,map_smul,smul_smul]

theorem checks_le (A : Op X Y) (B : Op Y Z) : checks A ≤ checks (B.comp A) := by
  intro u hu
  obtain ⟨a,ha,p⟩ := link_iff.mp (check_iff.mp hu)
  apply check_iff.mpr
  refine link_iff.mpr ⟨a,ha,fun f => ?_⟩
  have e := p f
  rw [shift_zero] at e
  rw [shift_zero,LinearMap.comp_apply,e,map_smul]
  rfl

theorem locks_le (A : Op X Y) (f : X → ℂ) : locks A ≤ modes (A f) := by
  intro v hv
  obtain ⟨c,hc,e⟩ := link_iff.mp (lock_iff.mp hv)
  exact ⟨c,hc,by simpa using e f⟩

end
end AbelPauli
#print axioms AbelPauli.link_iff
#print axioms AbelPauli.links.comp
