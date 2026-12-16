/- A constructive classification in the flat basis. The antiunitary,
when needed, is separated explicitly from the allowable corrections. -/
import StrangeLift

namespace StrangeClassify
open StrangeCubic StrangeLift StrangeFourier StrangePhase Complex
open scoped ComplexConjugate
noncomputable section

def flip (u : T) : T := ⟨conj u.x,conj u.y,conj u.z⟩
def quadGate (u : T) : T := ⟨u.x,ω*u.y,ω*u.z⟩
def rotate {α : Type} (a : Three α) : Three α := ⟨a.y,a.z,a.x⟩
def reflect {α : Type} (a : Three α) : Three α := ⟨a.x,a.z,a.y⟩

theorem flip_spec (u : T) : spec (flip u) = reflect (spec u) := by
  have r : dif (flip u) = flip (dif u) := by
    simp [dif,flip,map_mul]
  unfold spec
  rw [r]
  generalize dif u = a
  have eq (x : ℂ) : normSq (conj x) = normSq x := Complex.normSq_conj _
  change power (flip a) = reflect (power a)
  suffices h : power (flip a) =
        ⟨normSq (conj (a.x+a.y+a.z)),normSq (conj (a.x+conj ω*a.y+ω*a.z)),
          normSq (conj (a.x+ω*a.y+conj ω*a.z))⟩ by
    rw [h,eq,eq,eq]; rfl
  simp [power,flip,map_mul,map_add]

theorem quad_spec (u : T) : spec (quadGate u) = rotate (spec u) := by
  have r : dif (quadGate u) =
      ⟨conj ω*(dif u).x,(dif u).y,ω*(dif u).z⟩ := by
    simp only [quadGate,dif,map_mul,Three.mk.injEq]
    refine ⟨?_,?_,?_⟩
    · ring
    · linear_combination (conj u.z*u.y)*StrangeFourier.unit
    · ring
  unfold spec
  rw [r]
  generalize dif u = a
  have b : conj ω * conj ω = ω := by
    rw [← sq,← map_pow,sq_bar,starRingEnd_self_apply]
  have eq (x : ℂ) : normSq (conj ω*x) = normSq x := by
    rw [map_mul,Complex.normSq_conj,mag,one_mul]
  suffices h : power ⟨conj ω*a.x,a.y,ω*a.z⟩ =
        ⟨normSq (conj ω*(a.x+ω*a.y+conj ω*a.z)),
          normSq (conj ω*(a.x+conj ω*a.y+ω*a.z)),
          normSq (conj ω*(a.x+a.y+a.z))⟩ by
    rw [h,eq,eq,eq]; rfl
  simp only [power,Three.mk.injEq]
  refine ⟨congrArg normSq ?_,congrArg normSq ?_,congrArg normSq ?_⟩
  · linear_combination -a.y*StrangeFourier.unit - a.z*b
  · linear_combination -a.y*b
  · linear_combination a.z*sq_bar

theorem flat_quad {u : T} (hu : Flat u) : Flat (quadGate u) :=
  ⟨hu.1,U.mul StrangeFourier.unit hu.2.1,U.mul StrangeFourier.unit hu.2.2⟩

theorem flat_flip {u : T} (hu : Flat u) : Flat (flip u) :=
  ⟨hu.1.star,hu.2.1.star,hu.2.2.star⟩

def turn (u : T) (i : ℕ) : T :=
  if i = 0 then u else if i = 1 then quadGate u else quadGate (quadGate u)

theorem orient {u v : T} (hu : Flat u) (h : Same (spec u) (spec v)) :
    ∃ (w : T) (i : ℕ), (w = u ∨ w = flip u) ∧ i < 3 ∧ Flat (turn w i) ∧
                           spec (turn w i) = spec v := by
  rcases h with h|h|h|h|h|h
  · exact ⟨u,0,.inl rfl,by decide,hu,h.symm⟩
  · refine ⟨u,1,.inl rfl,by decide,flat_quad hu,?_⟩
    exact (quad_spec u).trans h.symm
  · refine ⟨u,2,.inl rfl,by decide,flat_quad (flat_quad hu),?_⟩
    rw [h]; simp [turn,quad_spec,rotate]
  · exact ⟨flip u,0,.inr rfl,by decide,flat_flip hu,(flip_spec u).trans h.symm⟩
  · refine ⟨flip u,1,.inr rfl,by decide,flat_quad (flat_flip hu),?_⟩
    rw [h]; simp [turn,quad_spec,flip_spec,rotate,reflect]
  · refine ⟨flip u,2,.inr rfl,by decide,flat_quad (flat_quad (flat_flip hu)),?_⟩
    rw [h]; simp [turn,quad_spec,flip_spec,rotate,reflect]

/-- One of two possible input vectors, at most two quadratic gates,
a permutation (affine on three symbols) and a phased clock. -/
def correction (u v : T) : Prop :=
  ∃ (i : ℕ) (w : T) (g : ℂ) (j : ℕ),
    i < 3 ∧ Same (turn u i) w ∧ U g ∧ j < 3 ∧ v = withClock w g j

theorem classification {u v : T} (hu : Flat u) (hv : Flat v)
    (h : Same (spec u) (spec v)) : correction u v ∨ correction (flip u) v := by
  obtain ⟨w,i,hw,hi,hw',he⟩ := orient hu h
  obtain ⟨t,g,j,a,b,c,d⟩ := ordered hw' hv he
  have r : correction w v := ⟨i,t,g,j,hi,a,b,c,d⟩
  rcases hw with h|h
  · exact .inl (h ▸ r)
  · exact .inr (h ▸ r)

#print axioms classification
end
end StrangeClassify
