import TernaryIndex

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

open AbelPauli RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {k h : Fin r → V n} {s t : W r} {v x z : V n} {f g : W n → ℂ}
    {K : AddSubgroup (Label (W n))}

variable {y y' : Q → ℂ} {m : ℤ} {A : Op (W n) Q} {a : Good k} {p : L}

open StrangePhase
open StrangeCubic (Three T U Flat Same)
variable {u u' : T}

open StrangeOrbits (Target)
variable {i j : Target}

/-- A terminal correction is projective Clifford equivalence. Conjugation
is deliberately absent. -/
def wanted (q : Aim) (y : Q → ℂ) :=
  match q with
  | .any => equatorial y
  | .ref => Orbit y (ket (goal .R))
  | .phase => Orbit y (ket (goal .T)) ∨ Orbit y (ket (goal .U))
  | .pos => Orbit y (ket (goal .T))
  | .neg => Orbit y (ket (goal .U))
  | .other => equatorial y ∧ ∀ i,¬Orbit y (ket (goal i))

theorem orbit_equatorial (h : equatorial y) (w : Orbit y y') : equatorial y' := by
  have e := w.ne h.1
  obtain ⟨U,c,hc,rfl⟩ := w
  refine ⟨e,(magic_iff e).mpr ?_,(flat_iff e).mpr ?_⟩
  · intro v nv
    obtain ⟨u,rfl⟩ := (axisMap U).surjective v
    rw [profile_scale hc,profile_move]
    exact (magic_iff h.1).mp h.2.1 u ((map_ne_zero_iff _ (axisMap U).injective).mp nv)
  obtain ⟨v,n,z⟩ := (flat_iff h.1).mp h.2.2
  exact ⟨axisMap U v,(map_ne_zero_iff _ (axisMap U).injective).mpr n,
    by rw [profile_scale hc,profile_move,z]⟩

theorem wanted.eqt {q : Aim} (h : wanted q y) : equatorial y := by
  have m {i} (t : Orbit y (ket (goal i))) := orbit_equatorial (goal_eqt i) t.symm
  cases q with
  | any => exact h
  | other => exact h.1
  | phase => exact Or.elim h m m
  | ref | pos | neg => exact m h

theorem max_tag (m : ℤ) (y : Q → ℂ) : tag m y≤4 := by
  unfold tag measure kind
  dsimp only
  split_ifs <;> decide

theorem on_grid_win (a : OnGrid m y) (z : 0<m) (h : y≠0) (q : Aim) :
    accepts q (tag m y)=true ↔ wanted q y := by
  cases q with
  | any => simpa [accepts,wanted] using a.any z h
  | ref => simpa [accepts,wanted,idx] using orbit_tag a z h .R
  | pos => simpa [accepts,wanted,idx] using orbit_tag a z h .T
  | neg => simpa [accepts,wanted,idx] using orbit_tag a z h .U
  | phase => simp [accepts,wanted,← orbit_tag a z h,idx]
  | other =>
    have b := max_tag m y
    simp only [accepts,beq_iff_eq,wanted,← a.any z h,← orbit_tag a z h]
    constructor
    · intro t;rw [t];refine ⟨by decide,fun i => ?_⟩;cases i <;> decide
    rintro ⟨n,f⟩
    have x := f .R
    have y := f .T
    have t := f .U
    simp only [idx] at x y t
    omega

def task (n : ℕ) (q : Aim) (A : Op (W n) Q) := wanted q (A (strange n))

theorem calibrated (n : ℕ) (q : Aim) :
    Calibrated (reward n q) (strange n) (task n q) := by
  refine ⟨?_,?_,?_⟩
  · intro A _ h v hv
    exact (wanted.eqt h).2.1 v (locks_le _ _ hv)
  · intro r k a e s A h
    obtain ⟨l,t,b,w⟩ := h
    have x : Readout a s A := ⟨e,l,t,b⟩
    have h := (wanted.eqt w).1
    have p := x.present.mp h
    rw [x.reward p,if_pos ((on_grid_win (x.exact_grid p) p h q).mpr w)]
  intro r k a e s
  by_cases p : 0<massIndex k s
  · by_cases z : chance n ((reward n q).last k s)=0
    · exact Or.inl z
    have give (A : Op (W n) Q) (l : Live A) (h : (sector a s).supports A) (b : checks A=group k) :
        task n q A ∧ chance n ((reward n q).last k s)=mass ((sector a s).proj (strange n)) := by
      have x : Readout a s A := ⟨e,l,h,b⟩
      have u := x.reward p q
      split at u
      · rename_i y
        exact ⟨(on_grid_win (x.exact_grid p) p (x.present.mpr p) q).mp y,u⟩
      exact (z u).elim
    obtain ⟨A,l,h,b⟩ := Decodable.signed (s:=sector a s) (a.schedule e)
    exact .inr ⟨fun B t v u => (give B t v u).1,(give A l h b).2⟩
  exact .inl (dead_reward k s (le_antisymm (le_of_not_gt p) (massIndex_nn a s)) q)

end

end Ternary
#print axioms Ternary.on_grid_win
#print axioms Ternary.calibrated
