import SynthControl
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {I J M X Y Z : Type} [Fintype I] [Fintype J] [Fintype M]
    [Fintype X] [Fintype Y] [Fintype Z] {f g : X → ℂ} {A : Op X Y} {B : Op Y Z}
    {F : I → Op X Y} {G : J → Op Y Z}

variable {e : I ↪ X} {T U : Op I I}

def place (e : I ↪ X) (T : Op I I) : Op X X :=
  LinearMap.id + (push e).comp ((T-LinearMap.id).comp (adj (push e)))

theorem pullback (a : I → X) (f : X → ℂ) : adj (push a) f=f ∘ a := by
  funext i
  change bracket (push a (point i)) f=f (a i)
  rw [push_point,first_point]

theorem place_eq (e : I ↪ X) (T : Op I I) (f : X → ℂ) :
    place e T f=f+push e (T (f ∘ e)-f ∘ e) := by
  rw [place,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,pullback];rfl

theorem place_in (e : I ↪ X) (T : Op I I) (f : X → ℂ) (i : I) :
    place e T f (e i)=T (f ∘ e) i := by
  rw [place_eq,Pi.add_apply,pushed e.injective,Pi.sub_apply,Function.comp_apply,add_sub_cancel]

theorem place_out (T : Op I I) (f : X → ℂ) {x : X} (n : x∉Set.range e) :
    place e T f x=f x := by rw [place_eq,Pi.add_apply,pushed_off e _ n,add_zero]

theorem place_fix (T : Op I I) {x : X} (n : x∉Set.range e) :
    place e T (point x)=point x := by
  have h : point x ∘ e=0 := funext fun i => if_neg fun q => n ⟨i,q⟩
  rw [place_eq,h,map_zero,sub_zero,map_zero,add_zero]

theorem adj_adj (A : Op X Y) : adj (adj A)=A := by
  apply LinearMap.ext;intro f;apply bracket_ext;intro g
  rw [pairing,pairing']

theorem adj_place (e : I ↪ X) (T : Op I I) :
    adj (place e T)=place e (adj T) := by
  apply LinearMap.ext;intro f;apply bracket_ext;intro g
  rw [pairing,place_eq,place_eq]
  have a (v x y : X → ℂ) : bracket v (x+y)=bracket v x+bracket v y := by
    simp [bracket,mul_add,sum_add_distrib]
  have b (v x y : X → ℂ) : bracket (x+y) v=bracket x v+bracket y v := by
    simp [bracket,add_mul,sum_add_distrib]
  rw [a,b,← pairing (push e),← pairing' (push e),pullback,pullback]
  have d (u v w : I → ℂ) : bracket (u-v) w=bracket u w-bracket v w := by
    simp [bracket,sub_mul,sum_sub_distrib]
  have k (u v w : I → ℂ) : bracket u (v-w)=bracket u v-bracket u w := by
    simp [bracket,mul_sub,sum_sub_distrib]
  rw [d,k,pairing]

theorem place_preserves (e : I ↪ X) (a : Preserves T) : Preserves (place e T) := by
  intro f g
  rw [← pairing,adj_place]
  congr 1
  funext x
  by_cases t : x∈Set.range e
  · obtain ⟨i,rfl⟩ := t
    have h : place e T g ∘ e=T (g ∘ e) := funext (place_in e T g)
    rw [place_in,h,a.adjoint];rfl
  rw [place_out _ _ t,place_out _ _ t]

theorem place_inRing (e : I ↪ X) (a : InRing p (array T)) : InRing p (array (place e T)) := by
  intro x y
  have h (j : X) : point y j∈ringP p := by unfold point;split <;> simp
  change place e T (point y) x∈_
  by_cases v : x∈Set.range e
  · obtain ⟨i,rfl⟩ := v
    rw [place_in]
    have g := a.apply (f:=point y ∘ e) (fun j => h _) i
    rwa [← linear_apply,linear_array] at g
  rw [place_out _ _ v];exact h _

end
end Synthesis
#print axioms Synthesis.place_preserves
#print axioms Synthesis.place_inRing
#print axioms Synthesis.adj_place
