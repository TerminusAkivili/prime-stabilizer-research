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
open Real Postselect
open Fidelity (joint power)
variable {L I : Type} [Fintype I] [Fintype L] {d n k p : ℕ} {a b γ : ℝ}

def dict (X : Type) [AddCommGroup X] [Fintype X] : Set (X → ℂ) := {v | v=0 ∨ Ray v}
def rank (f : X → ℂ) := sInf {n | Decomposes (dict X) (Fin n) f}
def approxRank (ε : ℝ) (f : X → ℂ) :=
  sInf {n : ℕ | ∃ v : X → ℂ, distanceSq f v ≤ ε^2 ∧ rank v=n}

theorem terms_basis (f : X → ℂ) : Decomposes (dict X) (Fin (Fintype.card X)) f := by
  let e := (Fintype.equivFin X).symm
  refine ⟨fun i => f (e i) • point (e i),fun i => ?_,?_⟩
  · by_cases h : f (e i)=0
    · exact Or.inl (by simp [h])
    exact Or.inr ((ray_point _).scale h)
  exact (e.sum_comp (fun x => f x • point x)).trans (delta_sum f)

theorem rank_spec (f : X → ℂ) : Decomposes (dict X) (Fin (rank f)) f :=
  Nat.sInf_mem (s:={n | Decomposes (dict X) (Fin n) f}) ⟨_,terms_basis _⟩

theorem rank_le (h : Decomposes (dict X) L f) : rank f ≤ Fintype.card L := by
  obtain ⟨u,hu,t⟩ := h
  let e := (Fintype.equivFin L).symm
  exact Nat.sInf_le (s:={n | Decomposes (dict X) (Fin n) f})
    ⟨fun i => u (e i),fun i => hu _,(e.sum_comp u).trans t⟩

theorem rank_prime (p : ℕ) [Fact p.Prime] [Module (ZMod p) X] (f : X → ℂ) :
    rank f = Weyl.rank p f := by
  have k : dict X={v|v=0 ∨ PauliLine.Ray p v} := by
    ext v;exact or_congr Iff.rfl (ray_prime_iff (p:=p))
  rw [rank,k];rfl

theorem rank_pos (h : f≠0) : 0<rank f := by
  by_contra! k
  have e := rank_spec f
  rw [Nat.eq_zero_of_le_zero k] at e
  obtain ⟨_,_,t⟩ := e
  exact h (by simpa using t.symm)

theorem Safe.terms {A : Op X Y} (a : Safe A) (h : Decomposes (dict X) L f) :
    Decomposes (dict Y) L (A f) := by
  obtain ⟨u,hu,t⟩ := h
  refine ⟨fun i => A (u i),fun i => ?_,by rw [← map_sum,t]⟩
  rcases hu i with hz|r
  · exact Or.inl (by simp [hz])
  exact or_iff_not_imp_left.mpr (a.on_vec r)

theorem Safe.rank_le {A : Op X Y} (a : Safe A) (f : X → ℂ) : rank (A f) ≤ rank f := by
  simpa only [Fintype.card_fin] using AbelPauli.rank_le (a.terms (rank_spec f))

theorem dict_copies (X : Type) [AddCommGroup X] [Fintype X] (n : ℕ) :
    tensorClosed (dict X) n (dict (Fin n → X)) := by
  intro u h
  by_cases z : ∃ i, u i=0
  · obtain ⟨i,hi⟩ := z
    exact Or.inl (funext (fun x => prod_eq_zero (mem_univ i) (congrFun hi (x i))))
  have r := ray_joint (Fin n) (fun _ => X) u (fun i => (h i).resolve_left
    (fun t => z ⟨i,t⟩))
  convert Or.inr r using 1

theorem rank_copies (n : ℕ) (f : X → ℂ) : rank (copies n f) ≤ rank f ^ n := by
  have h := rank_le (decomposition_copies _ _ _ (dict_copies X n) f (rank_spec f))
  simpa only [Fintype.card_fun,Fintype.card_fin] using h

theorem terms_pull {y : Y → ℂ} (e : X ≃+ Y) (h : Decomposes (dict Y) L y) :
    Decomposes (dict X) L (fun x => y (e x)) := by
  obtain ⟨u,hu,t⟩ := h
  refine ⟨fun i x => u i (e x),fun i => ?_,?_⟩
  · rcases hu i with hz|r
    · exact Or.inl (by dsimp;rw [hz];rfl)
    exact Or.inr (r.rename e)
  funext x;rw [sum_apply,← t,sum_apply]

end
end AbelPauli
#print axioms AbelPauli.rank_prime
#print axioms AbelPauli.Safe.rank_le
#print axioms AbelPauli.rank_copies
