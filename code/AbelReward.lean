import AbelHerald
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Real RegisterPath
variable {d n : ℕ} {γ a q : ℝ}

theorem Can.single (A : Channel X Unit (fun _ => Y)) (h : Can d γ (A.run () f) n a) :
    Can d γ f n a := by
  simpa using Can.process (f:=f) A (fun _ => a) (fun _ => h)

theorem Can.pre {v : X × Y → ℂ} (hv : Ray v) (k : mass v=1) (h : Can d γ (tap v f) n a) :
    Can d γ f n a := by
  apply Can.single (Channel.prep X hv k)
  apply Can.single (Channel.turn (Clifford.rename (cnot X Y)))
  exact Can.single ((Channel.turn (Clifford.fourier X)).withSide (X × Y)) h

theorem Can.select {J : Type} [Fintype J] {V : J → Type}
    [∀ j,AddCommGroup (V j)] [∀ j,Fintype (V j)]
    (A : Channel X J V) (i : J) (h : Can d γ (A.run i f) n (mass (A.run i f)-q)) :
    Can d γ f n (mass f-q) := by
  let w (j : J) := mass (A.run j f) - if i=j then q else 0
  have e : ∑ j,w j=mass f-q := by simp [w,sum_sub_distrib,A.total.total f]
  rw [← e]
  apply Can.process A w
  intro j
  by_cases k : i=j
  · subst j;simpa [w] using h
  simpa [w,k] using Can.discard (d:=d) (γ:=γ) (A.run j f) n

theorem tap_mass {v : X × Y → ℂ} (k : mass v=1) (f : X → ℂ) :
    mass (tap v f) = mass f := by
  let D := (Channel.turn (Clifford.fourier X)).withSide (X × Y)
  have l (x : X × X × Y → ℂ) : mass (D.run () x)=mass x := by
    simpa only [Fintype.sum_unique] using D.total.total x
  let T := Clifford.rename (cnot X Y)
  exact (l (T.map (pair f v))).trans ((T.mass_eq (pair f v)).trans
    ((mass_pair f v).trans (by rw [k,mul_one])))

theorem Can.postselect {K : X × Y → ℂ} (h : Ray K)
    (t : Can d γ (kernel K f) n (mass (kernel K f)-q)) :
    Can d γ f n (mass f-‖normal X*(Weyl.amplitude K)⁻¹‖^2*q) := by
  let c := normal X*(Weyl.amplitude K)⁻¹
  let G := tap (Weyl.normalize K) f
  have s : Can d γ (row (row G 0) 0) n (mass (row (row G 0) 0)-‖c‖^2*q) := by
    rw [show row (row G 0) 0=c • kernel K f from tap_zero K f,mass_scale,← mul_sub]
    exact t.scale c
  have a := Can.select (f:=row G 0) (q:=‖c‖^2*q) (Channel.read X Y) 0 s
  have b := Can.select (f:=G) (q:=‖c‖^2*q) (Channel.read (Dual X) (X × Y)) 0 a
  rw [show mass G=mass f from tap_mass (Weyl.unit h.1) _] at b
  exact Can.pre h.normal (Weyl.unit h.1) b

theorem Can.reward {A : Op X Y} (h : Safe A) (ne : A≠0) :
    ∃ w : ℝ,0<w ∧ ∀ (v : X → ℂ) (n : ℕ) (q : ℝ),
      Can d γ (A v) n (mass (A v)-q) → Can d γ v n (mass v-w*q) := by
  have k : matrix A ≠0 := by
    intro e
    apply ne
    rw [← matrix_op A,e]
    apply LinearMap.ext
    intro g;funext y;simp [kernel]
  let c := normal X*(Weyl.amplitude (matrix A))⁻¹
  have nc : c≠0 := mul_ne_zero (normal_ne X) (inv_ne_zero (Weyl.amp_ne k))
  refine ⟨‖c‖^2,pow_pos (norm_pos_iff.mpr nc) _,fun v n q t => ?_⟩
  exact Can.postselect (h.matrix_ray k) (by rwa [matrix_op])

end
end AbelPauli
#print axioms AbelPauli.Can.reward
