import RealParts
import TensorSites
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix RankTransfer
variable {I J N : Type} [Fintype I] [Fintype J] [Fintype N]
    {g : I → ℂ} {c : J → ℂ} {T : I → Matrix J J ℂ}

structure Concurrent (p : ℕ) [Fact p.Prime] {I J : Type} [Fintype J]
    (g : I → ℂ) (c : J → ℂ) (T : I → Matrix J J ℂ) : Prop where
  entries : ∀ i, InRing p (T i)
  acts : ∀ i, T i *ᵥ c=g i • c
  dual : ∀ i, (T i)ᴴ *ᵥ c=conj (g i) • c
  commute : ∀ i j, Commute (T i) (T j)
  adjoint : ∀ i j, Commute (T i)ᴴ (T j)

omit [Fintype I] in
theorem Concurrent.normal (h : Concurrent p g c T) (i : I) : IsStarNormal (T i) :=
  ⟨h.adjoint i i⟩

open Catalytic (product product_ne site_linear site_star)
open RealLift (RealEntry real_witness)

theorem combine (t : I×Bool → ℂ) (k : Kron L) (h : ∀ j, RealEntry p L (t j))
    (e : ∀ i,g i=t (i,false)+root p*t (i,true)) :
    ∃ (J : Type) (_ : Fintype J) (c : J → ℂ) (T : I → Matrix J J ℂ),
      c≠0 ∧ Concurrent p g c T := by
  choose d f A v m s n u using fun j => real_witness k (h j).1 (h j).2.1 (h j).2.2
  letI : ∀ j,Fintype (d j) := f
  let B (j : I×Bool) := Catalytic.place d j (A j)
  let W (i : I) (a : ℂ) := B (i,false)+a • B (i,true)
  have b (j : I×Bool) : InRing p (B j) := Sites.entries d j (m j)
  have acts (i : I) :
      W i (root p) *ᵥ product d v=g i • product d v ∧
      (W i (root p))ᴴ *ᵥ product d v=conj (g i) • product d v := by
    rw [e]
    exact site_linear d (i,false) (i,true) _ _ v _ _ _ (u _) (u _) (s _) (s _)
      (h _).2.1 (h _).2.1
  have l (i j : I) (a b : ℂ) : Commute (W i a) (W j b) := by
    have t (i j : I×Bool) : Commute (B i) (B j) := Sites.commute d A i j
    exact ((t _ _).add_right ((t _ _).smul_right b)).add_left
      (((t _ _).add_right ((t _ _).smul_right b)).smul_left a)
  refine ⟨_,inferInstance,product d v,fun i => W i (root p),product_ne d v n,
    fun i x y => (ringP p).add_mem (b (i,false) x y)
      ((ringP p).mul_mem (root_R p) (b (i,true) x y)),
    fun i => (acts i).1,fun i => (acts i).2,fun i j => l i j _ _,?_⟩
  intro i j
  unfold W B
  rw [conjTranspose_add,conjTranspose_smul,site_star,site_star,s,s]
  exact l i j _ _

end
end Synthesis
#print axioms Synthesis.Concurrent.normal
#print axioms Synthesis.combine
