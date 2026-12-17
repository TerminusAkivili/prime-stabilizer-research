import SynthDenominator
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

local notation "χ" => ZMod.stdAddChar

theorem mix_divides (h : SmallPrime p) (u : ZMod p → ℂ) (e : ∀ i,u i∈whole p)
    (j : ZMod p) : Divisible p (butterfly p (fun i => 1+(p:ℂ)*u i) j) := by
  let m := (if j=0 then (1:ℂ) else 0)+∑ k,χ (-(j*k))*u k
  have g : m∈whole p := by
    apply (whole p).add_mem (by split <;> simp)
    exact (whole p).sum_mem fun k _ => (whole p).mul_mem
      (whole_of_p (char_root (field_site p) _ _)) (e k)
  have v : ∑ k,χ (-(j*k))*(1+(p:ℂ)*u k)=(p:ℂ)*m := by
    simp only [mul_add,mul_one,sum_add_distrib,row_sum,m,mul_sum]
    by_cases t : j=0 <;> simp [t,mul_left_comm]
  rw [b_sum h,v]
  refine ⟨_,(whole p).mul_mem ((whole p).mul_mem (beta_pi h)
    ((whole p).neg_mem (root_bar p))) g,?_⟩
  rw [← pi_mass h,pi_flip];ring

theorem Divisible.whole (u : Divisible p z) : z∈Synthesis.whole p := by
  obtain ⟨w,h,rfl⟩ := u
  exact (Synthesis.whole p).mul_mem (pi_mem p) h

theorem reduce_group (s : Bench p) (h : SmallPrime p) (d : Elementary p X)
    (g : ∀ x,f x∈whole p) (j : ZMod p ↪ X) (a : ∀ i,j i∈dirty p f) :
    ∃ T : Op X X,Step s T ∧ (∀ i,Divisible p (T f (j i))) ∧
      ∀ x∉Set.range j,T f x=f x ∧ T (point x)=point x := by
  choose u v t w q using fun i => round_off h (g _) (mem_dirty.mp (a i))
  let b := Function.extend j u (fun _ => 1)
  have l (x) (n : x∉Set.range j) : b x=1 :=
    Function.extend_apply' _ _ _ n
  have ub (x : X) : Signed p (b x) := by
    by_cases r : x∈Set.range j
    · obtain ⟨i,rfl⟩ := r;rw [show b (j i)=u i from j.injective.extend_apply _ _ _];exact v i
    rw [l x r];exact Signed.one _
  have m := place_mixing s j (field_site p) d (fourier p) digit_period (butterfly_entries h)
  have bq : (diag b f) ∘ j=(fun i => 1+(p:ℂ)*t i) := by
    funext i
    change b (j i)*f (j i)=_
    rw [show b (j i)=u i from j.injective.extend_apply _ _ _,q]
  refine ⟨_,(phase_step s d h ub).then_do m,fun i => ?_,fun x n => ⟨?_,?_⟩⟩
  · rw [LinearMap.comp_apply,place_in,bq];exact mix_divides h t w i
  · rw [LinearMap.comp_apply,place_out _ _ n]
    change b x*f x=f x;rw [l x n,one_mul]
  · rw [LinearMap.comp_apply,diag_point,l x n,one_smul,place_fix _ n]

theorem shrink (s : Bench p) (h : SmallPrime p) (d : Elementary p X)
    (g : ∀ x,f x∈whole p) (v : bracket f f=(p:ℂ)^(n+1)) (b : (dirty p f).Nonempty) :
    ∃ T : Op X X,Step s T ∧ (∀ x,T f x∈whole p) ∧
      (dirty p (T f)).card < (dirty p f).card ∧ ∀ y,f y=0 → T (point y)=point y := by
  have c := Nat.le_of_dvd (card_pos.mpr b) (dirty_count h f g v)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α:=ZMod p) (β:=↥(dirty p f)) (by rw [ZMod.card,Fintype.card_coe];exact c)
  let j : ZMod p ↪ X := ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective⟩
  have k (i) : j i∈dirty p f := (e i).property
  obtain ⟨T,r,a,u⟩ := reduce_group s h d g j k
  have z (y) (t : y∈dirty p (T f)) : y∉Set.range j := by
    rintro ⟨i,rfl⟩;exact mem_dirty.mp t (a i)
  refine ⟨T,r,fun x => ?_,card_lt_card ⟨?_,?_⟩,fun y hy => ?_⟩
  · by_cases m : x∈Set.range j
    · obtain ⟨i,rfl⟩ := m;exact (a i).whole
    rw [(u x m).1];exact g x
  · intro x hx
    have t := mem_dirty.mp hx
    rw [(u x (z x hx)).1] at t;exact mem_dirty.mpr t
  · exact fun t => mem_dirty.mp (t (k 0)) (a 0)
  · apply (u y _).2
    rintro ⟨i,rfl⟩
    exact mem_dirty.mp (k i) (by rw [hy];exact Divisible.zero _)

end
end Synthesis
#print axioms Synthesis.reduce_group
#print axioms Synthesis.shrink
