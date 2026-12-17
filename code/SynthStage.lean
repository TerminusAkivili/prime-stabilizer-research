import SynthWire
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
    [AddCommGroup Z] [Fintype Z] {f g : X → ℂ} {A : Op X Y} {B : Op Y Z}
    {u : Label X}
open Postselect (Triple cubic)
open RegisterPath (normal normal_sq normal_ne)
open Planar (cubicUnit unit_cubic)
variable {s : Bench p} {I J : Type} [Fintype I] [Fintype J]
    {F : s.Θ → I → Op X Y} {G : s.Θ → J → Op Y Z}

/-- A complete preparation on fresh copies. Every record leaves the other
register (and any reference) intact, including records outside D. -/
def Stage (s : Bench p) (u : X → ℂ) :=
  ∃ (I : Type) (_ : Fintype I) (v : s.Θ → I → X → ℂ) (D : Finset I),
    (∀ Y : Type,∀ [AddCommGroup Y] [Fintype Y],
      Raw s (fun θ i => attach (X:=Y) (v θ i))) ∧
    ∀ θ,(∀ i∈D,∃ z : ℂ,v θ i=z • u) ∧ (∃ i∈D,v θ i≠0)

omit [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] in
theorem pair_scale (f : X → ℂ) (g : Y → ℂ) (z w : ℂ) :
    pair (z • f) (w • g)=(z*w) • pair f g :=
  funext fun _ => mul_mul_mul_comm _ _ _ _

theorem uniform_mass (X : Type) [Fintype X] [Nonempty X] :
    mass (fun _ : X => normal X)=1 := by
  simpa [mass,mul_comm] using normal_sq X

theorem Stage.bare (s : Bench p) (e : Elementary p X) :
    Stage s (point (0:X)) :=
  ⟨Unit,inferInstance,fun _ _ => point 0,univ,fun _ _ _ =>
    .free (.prep _ (ray_point _) (mass_point _) e),
    fun _ => ⟨fun _ _ => ⟨1,(one_smul _ _).symm⟩,(),mem_univ _,(ray_point _).1⟩⟩

theorem Stage.pair {f : X → ℂ} {g : Y → ℂ} (a : Stage s f) (b : Stage s g) :
    Stage s (AbelPauli.pair f g) := by
  obtain ⟨I,i,v,C,h,e⟩ := a;obtain ⟨J,j,u,D,k,d⟩ := b
  refine ⟨I×J,inferInstance,fun θ l => AbelPauli.pair (v θ l.1) (u θ l.2),C ×ˢ D,
    fun Z _ _ => ?_,fun θ => ⟨?_,?_⟩⟩
  · have t := ((h Z).seq (k (Z×X))).after (Direct.wire s
      (AddEquiv.prodAssoc : (Z×X)×Y ≃+ Z×X×Y))
    exact t.rewrite fun _ _ _ => wire_assoc _ _ _
  · rintro ⟨j,w⟩ m;obtain ⟨x,y⟩ := mem_product.mp m
    obtain ⟨a,v⟩ := (e θ).1 j x
    obtain ⟨b,u⟩ := (d θ).1 w y
    exact ⟨a*b,by dsimp only; rw [v,u,pair_scale]⟩
  obtain ⟨x,c,a⟩ := (e θ).2;obtain ⟨y,k,b⟩ := (d θ).2
  exact ⟨(x,y),mem_product.mpr ⟨c,k⟩,pair_ne a b⟩

set_option maxHeartbeats 500000 in
theorem Stage.cubic (s : Bench p) (t₀ : s.Θ) : Stage s (cubicUnit p) := by
  obtain ⟨n,I,i,A,r,u,v⟩ := s.ready
  letI : Nonempty I := ⟨(v t₀).choose⟩
  unfold AbelPauli.Branch at r
  choose M m D h j e using r
  letI := m
  let V (θ : s.Θ) (l : Σ i,M i) :=
    normal I • D l.1 l.2 (copies n (s.state θ))
  refine ⟨Σ i,M i,inferInstance,V,univ.filter (fun l => l.2=j l.1),
    fun X _ _ => ?_,fun θ => ⟨?_,?_⟩⟩
  · let C (i : I) := normal I • (LinearMap.id : Op X X)
    have a : Raw s (fun _ => C) := .free (.coin _ (uniform_mass I))
    let E (i : I) := fun (_ : s.Θ) l => secondOp X (D i l)
    have b (i : I) : Raw s (E i) := (Raw.free (s:=s) (h i)).other X
    have g := a.adapt (M:=M) (G:=fun i θ l =>
      (E i θ l).comp (attach (copies n (s.state θ))))
      (fun i => ((Raw.load (s:=s) (X:=X) n).seq (b i)).rename (Equiv.uniqueProd (M i) Unit).symm)
    refine g.rewrite fun θ l x => ?_
    change secondOp X _ (AbelPauli.pair (normal I • point x) (copies n (s.state θ)))=_
    rw [second_pair]
    funext y
    change normal I*point x y.1*_ = point x y.1*(normal I*_)
    ring
  · rintro ⟨i,l⟩ g
    have b : l=j i := (mem_filter.mp g).2
    obtain ⟨z,m⟩ := u i θ
    refine ⟨normal I*z,?_⟩
    simp only [V,b,e,m,smul_smul]
  obtain ⟨i,b⟩ := v θ
  exact ⟨⟨i,j i⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,by simp only [V,e];exact smul_ne_zero (normal_ne I) b⟩

end
end Synthesis
#print axioms Synthesis.Stage.cubic
#print axioms Synthesis.Stage.pair
