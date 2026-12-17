import AbelCompact
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

variable {d : ℕ} {γ ε : ℝ}

theorem rate_turn (d : ℕ) (γ : ℝ) (T : Clifford X Y) (f : X → ℂ) :
    rate d γ (T.map f) = rate d γ f := by
  have k {I J : Type} [AddCommGroup I] [Fintype I] [AddCommGroup J] [Fintype J]
      (S : Clifford I J) (v : I → ℂ) : scores d γ (S.map v) ⊆ scores d γ v := by
    rintro b ⟨h,t,n,hn,e⟩
    refine ⟨h,t,n,hn,?_⟩
    letI : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a=b)
    let D := (Channel.turn S).repetition (Fin n)
    have s (z : Fin n → Unit) : D.run z (copies n v)=copies n (S.map v) :=
      together_on (fun _ => S.map.toLinearMap) (fun _ => v)
    have w := Can.process (d:=d) (γ:=γ) (n:=n) (f:=copies n v) D
      (fun _ => Real.exp (-(n:ℝ)*b)) (fun z => by rw [s]; convert e using 1)
    rw [Fintype.sum_unique] at w
    convert w using 1
  apply congrArg sSup
  exact Set.Subset.antisymm (k T f) (by simpa [Clifford.symm] using k T.symm (T.map f))

theorem dist_turn (T : Clifford X Y) (f : X → ℂ) : dist (T.map f)=dist f := by
  have e : overlaps (T.map f)=overlaps f := by
    ext a
    constructor
    · rintro ⟨g,hg,k,t⟩
      obtain ⟨v,rfl⟩ := T.map.surjective g
      rw [T.mass_eq] at k
      rw [T.gram] at t
      exact ⟨v,T.ray_iff.mp hg,k,t⟩
    rintro ⟨g,hg,k,t⟩
    exact ⟨T.map g,T.ray hg,(T.mass_eq _).trans k,by rwa [T.gram]⟩
  rw [dist,dist,best,best,e]

theorem finite_floor {I : Type} [Finite I] (q : I → ℝ) (h : ∀ i,0<q i) :
    ∃ a : ℝ,0<a ∧ ∀ i,a ≤ q i := by
  cases isEmpty_or_nonempty I with
  | inl t => exact ⟨1,one_pos,fun i => (t.false i).elim⟩
  | inr t =>
    letI := Fintype.ofFinite I
    obtain ⟨j,_,hj⟩ := exists_min_image univ q univ_nonempty
    exact ⟨q j,h j,fun i => hj i (mem_univ _)⟩

theorem use_size {I : Type} [Fintype I] (E : I ≃ X) {a : ℝ}
    (k : ∀ (G : AddCommGroup I), letI := G
      (∀ x : I,d • x=0) → ∀ f : I → ℂ,mass f=1 → ε≤dist f → a≤rate d γ f)
    (h : ∀ x : X,d • x=0) (e : mass f=1) (l : ε≤dist f) : a≤rate d γ f := by
  letI := E.addCommGroup
  let T := Clifford.rename E.addEquiv.symm
  have b (x : I) : d • x=0 := by
    apply E.addEquiv.injective
    rw [map_nsmul,h,map_zero]
  rw [← rate_turn d γ T f]
  exact k _ b (T.map f) ((T.mass_eq _).trans e) (l.trans_eq (dist_turn T f).symm)

theorem bounded_size (d : ℕ) (hg : 0<γ) (he : 0<ε) (B : ℕ) :
    ∃ a : ℝ,0<a ∧ ∀ (X : Type) [AddCommGroup X] [Fintype X],
      Fintype.card X≤B → (∀ x : X,d • x=0) →
      ∀ f : X → ℂ,mass f=1 → ε≤dist f → a≤rate d γ f := by
  have k (n : Fin (B+1)) : ∃ a : ℝ,0<a ∧ ∀ (G : AddCommGroup (Fin n.val)),
      letI := G
      (∀ x : Fin n.val,d • x=0) →
      ∀ f : Fin n.val → ℂ,mass f=1 → ε≤dist f → a≤rate d γ f := by
    let I := Fin n.val
    letI : Finite (AddCommGroup I) := Finite.of_injective
      (fun G : AddCommGroup I => @Add.add I G.toAdd) (fun _ _ h => AddCommGroup.ext h)
    have w (G : AddCommGroup I) : ∃ a : ℝ,0<a ∧
        ((∀ x : I,d • x=0) → ∀ f : I → ℂ,mass f=1 → ε≤dist f → a≤rate d γ f) := by
      by_cases h : ∀ x : I,d • x=0
      · obtain ⟨a,ha,t⟩ := fixed_dimension h hg he
        exact ⟨a,ha,fun _ => t⟩
      exact ⟨1,one_pos,fun e => (h e).elim⟩
    choose q hq t using w
    obtain ⟨a,ha,s⟩ := finite_floor q hq
    exact ⟨a,ha,fun G h f e l => (s G).trans (t G h f e l)⟩
  choose q hq t using k
  obtain ⟨a,ha,s⟩ := finite_floor q hq
  refine ⟨a,ha,?_⟩
  intro X _ _ hn h f e l
  let i : Fin (B+1) := ⟨Fintype.card X,by omega⟩
  let E : Fin i.val ≃ X := (Fintype.equivFin X).symm
  exact (s i).trans (use_size E (t i) h e l)

end
end AbelPauli
#print axioms AbelPauli.bounded_size
