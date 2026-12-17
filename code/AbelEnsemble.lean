import AbelTrial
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

variable {I : Type} [Fintype I] {s : Code X} {t : I → Code X} {F : J → Op X Y}
    {K : AddSubgroup (Label X)} {D : Finset J} {c : ℝ}

def resolves (s : Code X) (t : I → Code X) := ∀ g,∑ i,(t i).proj g=s.proj g

def selected (s : Code X) (F : J → Op X Y) (D : Finset J) :=
  D.filter (fun j => s.supports (F j))

omit [Fintype J] [AddCommGroup Y] [Fintype Y] in
theorem selected_iff (j : J) : j ∈ selected s F D ↔ j ∈ D ∧ s.supports (F j) :=
  mem_filter

/-- The surviving records of an instrument, restricted to a signed sector. -/
structure Ensemble (s : Code X) (F : J → Op X Y) (D : Finset J)
    (K : AddSubgroup (Label X)) (c : ℝ) : Prop where
  live : ∀ j ∈ D,Live (F j)
  check : ∀ j ∈ D,checks (F j)=K
  test : ∀ j ∈ D,s.supports (F j)
  total : ∀ g,∑ j ∈ D,mass (F j g)=c*mass (s.proj g)

omit [Fintype J] in
theorem Ensemble.restrict (b : Ensemble s F D K c) (u : Code X)
    (h : s.supports u.proj) (k : u.group≤K) : Ensemble u F (selected u F D) K c := by
  refine ⟨fun j hj => b.live j ((selected_iff _).mp hj).1,
    fun j hj => b.check j ((selected_iff _).mp hj).1,
    fun _ hj => ((selected_iff _).mp hj).2,fun g => ?_⟩
  rw [selected,sum_filter,← s.include_of_test u h g,← b.total]
  apply sum_congr rfl
  intro j hj
  split_ifs with a
  · rw [a]
  · have z := (u.select (A:=F j) (by rw [b.check j hj];exact k)).resolve_left a
    exact ((mass_zero _).mpr (show (F j).comp u.proj g=0 by rw [z];rfl)).symm

omit [Fintype J] in
theorem Ensemble.cover (b : Ensemble s F D K c) (h : resolves s t)
    (k : ∀ i,(t i).group≤K) (j : J) (d : j ∈ D) :
    ∃ i,j ∈ selected (t i) F D := by
  by_contra! n
  apply (b.live j d).ne
  apply LinearMap.ext;intro g
  rw [← b.test j d,← h,map_sum]
  apply sum_eq_zero
  intro i _
  have z := ((t i).select (A:=F j) (by rw [b.check j d];exact k i)).resolve_left
    (fun a => n i ((selected_iff _).mpr ⟨d,a⟩))
  change (F j).comp (t i).proj g=0
  rw [z];rfl

omit [Fintype J] in
theorem Ensemble.split_le (b : Ensemble s F D K c) (h : resolves s t)
    (k : ∀ i,(t i).group≤K) (v : J → ℝ) (nv : ∀ j ∈ D,0≤v j) :
    ∑ j ∈ D,v j ≤ ∑ i,∑ j ∈ selected (t i) F D,v j := by
  simp only [selected,sum_filter]
  rw [sum_comm (s:=univ) (t:=D)]
  apply sum_le_sum
  intro j hj
  obtain ⟨i,hi⟩ := b.cover h k j hj
  have g := ((selected_iff _).mp hi).2
  refine le_trans ?_ (single_le_sum
    (f:=fun l => if (t l).supports (F j) then v j else 0) ?_ (mem_univ i))
  · simp [g]
  · intro l _;dsimp only;split_ifs;exact nv j hj;exact le_rfl

omit [Fintype J] in
theorem Ensemble.coeff (b : Ensemble s F D K c) (e : K=s.group) :
    ∃ r : J → ℝ,(∀ j ∈ D,0<r j ∧ Factor (F j) s.proj (r j)) ∧ ∑ j ∈ D,r j=c := by
  have h (j : J) : ∃ d : ℝ,j ∈ D → 0<d ∧ Factor (F j) s.proj d := by
    by_cases t : j ∈ D
    · obtain ⟨d,g⟩ := s.ratio (b.test j t) (b.live j t) ((b.check j t).trans e)
      exact ⟨d,fun _ => g⟩
    exact ⟨0,fun u => (t u).elim⟩
  choose r hr using h
  refine ⟨r,hr,?_⟩
  obtain ⟨g,hg⟩ := s.active
  apply mul_right_cancel₀ (mass_pos hg).ne'
  rw [sum_mul,← b.total]
  exact sum_congr rfl fun j hj => (s.factor _ (hr j hj).2 g).symm

end
end AbelPauli
#print axioms AbelPauli.Ensemble.restrict
#print axioms AbelPauli.Ensemble.coeff
