import AbelDecodeAll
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

def Wins (ok : Op X T → Prop) (s : Code X) :=
  ∀ A,Live A → s.supports A → checks A=s.group → ok A

theorem Decodable.fixed (d : Decodable p T K) (r : Resolution K t)
    (ok : Op X T → Prop) :
    ∃ a,Static p ok a ∧ ∀ f (v : I → ℝ),(∀ i,v i=0 ∨
      Wins ok (t i) ∧ v i=mass ((t i).proj f)) → ∑ i,v i≤a f := by
  obtain ⟨J,n,G,q,e⟩ := d
  let D := univ.filter fun j => ok (G j)
  refine ⟨fun f => ∑ j ∈ D,mass (G j f),⟨J,n,G,D,q,
    fun _ hj => (mem_filter.mp hj).2,fun _ => rfl⟩,?_⟩
  intro f v b
  dsimp only
  rw [r.on_set G D e]
  apply sum_le_sum
  intro i _
  rcases b i with h|⟨w,h⟩
  · rw [h];exact sum_nonneg fun _ _ => mass_nonneg _
  rw [h]
  apply le_of_eq
  apply Eq.trans (q.regular.balanced.total _).symm
  symm
  apply sum_subset (subset_univ D)
  intro j _ hj
  apply (mass_zero _).mpr
  by_contra a
  have g : G j≠0 := fun z => a (by rw [z];rfl)
  have u := (e j g).trans (r.group i).symm
  apply hj
  refine mem_filter.mpr ⟨mem_univ _,w _ ⟨q.regular.safe j,g⟩ ?_ u⟩
  exact ((t i).select u.ge).resolve_right (fun z =>
    a (show (G j).comp (t i).proj f=0 by rw [z];rfl))

theorem Decodable.finish (d : Decodable p T s.group) (h : Wins ok s) :
    Run p ok s.proj (fun f => mass (s.proj f)) := by
  obtain ⟨J,n,G,q,e⟩ := d
  have w : (fun f => mass (s.proj f)) =
      (fun f => ∑ j,mass ((G j).comp s.proj f)) :=
    funext fun f => (q.regular.balanced.total _).symm
  rw [w]
  refine .step _ (v:=fun j f => mass ((G j).comp s.proj f)) q ?_
  intro j
  change Run p ok ((G j).comp s.proj) (fun f => mass ((G j).comp s.proj f))
  by_cases z : (G j).comp s.proj=0
  · rw [z,show (fun f => mass ((0:Op X T) f))=0 from funext fun _ => (mass_zero _).mpr rfl]
    exact .quit _
  have u := e j (post_live z)
  have t := (s.select u.ge).resolve_right z
  rw [show (G j).comp s.proj=G j from LinearMap.ext t]
  exact .accept _ (h _ ⟨q.regular.safe j,post_live z⟩ t u)

/-- A selected set of nonzero continuations suffices for a lower
bound. The other records can always be rejected. -/
theorem Run.choose {G : J → Op Y Z} (q : Schedule p G) (A : Op X Y)
    (b : I → J) (inj : Function.Injective b) (v : I → (X → ℂ) → ℝ)
    (h : ∀ i,Run p ok ((G (b i)).comp A) (v i)) :
    Run p ok A (fun f => ∑ i,v i f) := by
  let u := fun j => if e : ∃ i,b i=j then v e.choose else 0
  have z (i : I) : u (b i)=v i := by
    have e : ∃ k,b k=b i := ⟨i,rfl⟩
    simp only [u,dif_pos e,inj e.choose_spec]
  have r (j : J) : Run p ok ((G j).comp A) (u j) := by
    by_cases e : ∃ i,b i=j
    · obtain ⟨i,rfl⟩ := e
      rw [z];exact h i
    simp only [u,dif_neg e]
    exact .quit _
  have e : (fun f => ∑ i,v i f)=(fun f => ∑ j,u j f) := by
    funext f
    rw [← sum_subset (s₁:=univ.image b) (subset_univ _) (f:=fun j => u j f)
      (by intro j _ hj;have n : ¬∃ i,b i=j := by simpa using hj
          simp [u,n]),sum_image inj.injOn]
    simp [z]
  rw [e];exact .step _ q r

end
end AbelPauli
#print axioms AbelPauli.Decodable.fixed
#print axioms AbelPauli.Decodable.finish
#print axioms AbelPauli.Run.choose
