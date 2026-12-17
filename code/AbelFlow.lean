import AbelLink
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

/-- Nonzero stabilizer Kraus operator, including its normalization factor. -/
structure Live (A : Op X Y) : Prop where
  safe : Safe A
  ne : A≠0

omit [AddCommGroup X] [AddCommGroup Y] [Fintype Y] in
theorem matrix_ne (h : A≠0) : matrix A≠0 := by
  intro e
  apply h
  rw [← matrix_op A,e]
  ext f y
  simp [kernel]

theorem Live.ray (h : Live A) : Ray (matrix A) := h.safe.matrix_ray (matrix_ne h.ne)

omit [Fintype X] [Fintype Y] in
theorem jointly (t : Label (X × Y)) : ∃ u v,t=jointLabel u v := by
  obtain ⟨x,y,h⟩ := unmerge t
  exact ⟨(mirror X).symm x,y,by simpa [jointLabel] using h⟩

omit [Fintype X] [Fintype Y] in
theorem skew_joint (u a : Label X) (v b : Label Y) :
    skew (jointLabel u v) (jointLabel a b)=skew u (-a)*skew v b := by
  rw [jointLabel,jointLabel,merge,skew_hom,skew_left,skew_right]
  simp [mirror,skew]

omit [Fintype X] [Fintype Y] in
theorem joint_iff (u a : Label X) (v b : Label Y) :
    skew (jointLabel u v) (jointLabel a b)=1 ↔ skew u a=skew v b := by
  rw [skew_joint]
  have t := back (skew u) a
  constructor
  · intro e
    exact mul_left_cancel₀ (left_ne_zero_of_mul (by rw [t];exact one_ne_zero)) (t.trans e.symm)
  · intro e; rw [← e,t]

theorem links.skew (p : links A u v) (q : links A a b) (h : A≠0) : skew u a=skew v b :=
  (joint_iff _ _ _ _).mp (commuting (matrix_ne h) p q)

theorem Live.complete (h : Live A) (p : ∀ x y,links A x y → skew u x=skew v y) :
    links A u v := by
  apply h.ray.2
  rw [mem_perp]
  intro t ht
  obtain ⟨x,y,rfl⟩ := jointly t
  exact (joint_iff _ _ _ _).mpr (p x y ht)

theorem Live.iso (h : Live A) : checks A ≤ perp (checks A) := by
  intro x hx y hy
  simpa using (check_iff.mp hy).skew (check_iff.mp hx) h.ne

def sources (A : Op X Y) : AddSubgroup (Label X) where
  carrier := {u | ∃ v,links A u v}
  zero_mem' := ⟨_,links.zero A⟩
  add_mem' := by rintro x y ⟨v,h⟩ ⟨w,q⟩;exact ⟨_,h.add q⟩
  neg_mem' := by rintro x ⟨v,h⟩;exact ⟨-v,by simpa using (links.zero A).sub h⟩

def targets (A : Op X Y) : AddSubgroup (Label Y) where
  carrier := {v | ∃ u,links A u v}
  zero_mem' := ⟨_,links.zero A⟩
  add_mem' := by rintro x y ⟨v,h⟩ ⟨w,q⟩;exact ⟨_,h.add q⟩
  neg_mem' := by rintro x ⟨v,h⟩;exact ⟨-v,by simpa using (links.zero A).sub h⟩

theorem Live.sources (h : Live A) : sources A = perp (checks A) := by
  have e : perp (AbelPauli.sources A)=checks A := by
    ext x
    rw [mem_perp,check_iff]
    constructor
    · intro g; exact h.complete (fun u v p => by rw [skew_zero]; exact g _ ⟨_,p⟩)
    · rintro g y ⟨v,p⟩;simpa using g.skew p h.ne
  rw [← e,twice]

theorem Live.targets (h : Live A) : targets A = perp (locks A) := by
  have e : perp (AbelPauli.targets A)=locks A := by
    ext x
    rw [mem_perp,lock_iff]
    constructor
    · intro g; exact h.complete (fun u v p => by rw [skew_zero]; exact (g _ ⟨_,p⟩).symm)
    · rintro g y ⟨v,p⟩;simpa using (g.skew p h.ne).symm
  rw [← e,twice]

theorem Live.from (h : Live A) (p : u ∈ perp (checks A)) : ∃ v,links A u v := by
  rw [← h.sources] at p
  exact p

theorem Live.to (h : Live A) (p : v ∈ perp (locks A)) : ∃ u,links A u v := by
  rw [← h.targets] at p
  exact p

theorem links.in_source (p : links A u v) (h : Live A) : u ∈ perp (checks A) := by
  rw [← h.sources];exact ⟨_,p⟩

theorem links.in_target (p : links A u v) (h : Live A) : v ∈ perp (locks A) := by
  rw [← h.targets];exact ⟨_,p⟩

end
end AbelPauli
#print axioms AbelPauli.Live.complete
#print axioms AbelPauli.Live.targets
