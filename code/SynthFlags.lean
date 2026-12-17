import SynthBlocks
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
variable {c : X → ℂ} {t : Y → ℂ} {a₀ : Y} {all : Bool}

open Weyl (Register)

omit [AddCommGroup Y] [Fintype Y] [Fintype Z] [Fintype J] in
theorem flag_injection (u : Y ↪ J) (v : J ↪ Z) (y₀ : Y) :
    ∃ e : J ↪ (ZMod p × Z)×Y,∀ y,e (u y)=(0,y) := by
  letI : Nonempty Y := ⟨y₀⟩
  let w := Function.invFun u
  let a (j : J) : (ZMod p × Z)×Y :=
    if j∈Set.range u then (0,w j) else ((1,v j),y₀)
  have b (y) : a (u y)=(0,y) :=
    (if_pos (Set.mem_range_self y)).trans (Prod.ext rfl (Function.leftInverse_invFun u.injective y))
  have r (j) (n : j∉Set.range u) : a j=((1,v j),y₀) := if_neg n
  refine ⟨⟨a,?_⟩,b⟩
  intro i j e
  by_cases m : i∈Set.range u
  · obtain ⟨y,rfl⟩ := m
    by_cases q : j∈Set.range u
    · obtain ⟨x,rfl⟩ := q;rw [b,b] at e;exact congrArg u (congrArg Prod.snd e)
    rw [b,r j q] at e;exact (zero_ne_one (congrArg (fun t => t.1.1) e)).elim
  by_cases q : j∈Set.range u
  · obtain ⟨x,rfl⟩ := q
    rw [b,r i m] at e;exact (one_ne_zero (congrArg (fun t => t.1.1) e)).elim
  rw [r i m,r j q] at e;exact v.injective (congrArg (fun t => t.1.2) e)

def flagged {X Y Z : Type} (D : Z×Y → Op X X) : Op X (Z×Y×X) where
  toFun f t := D (t.1,t.2.1) f t.2.2
  map_add' f g := by funext t;rw [map_add];rfl
  map_smul' z f := by funext t;rw [map_smul];rfl

variable {D : Z×Y → Op X X}

omit [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] in
theorem flagged_iso (h : Balanced (V:=fun _ => X) D) : Preserves (flagged D) := by
  intro f g
  rw [← h f g]
  unfold bracket
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => by rw [Fintype.sum_prod_type];rfl

theorem flag_gate (m : Implements s) (e : Elementary p X) (d : Elementary p Y)
    (g : Elementary p Z) (h : Balanced (V:=fun _ => X) D)
    (k : ∀ i,InRing p (array (D i))) : Gate s (flagged D) :=
  Implements.operator m e (both g (both d e))
    (fun i j => k (i.1,i.2.1) i.2.2 j) (flagged_iso h)

theorem read_success {A : Op X (Z×Y×X)} {v : Z → Y → ℂ} (h : Gate s A)
    (n : c≠0) (u : t≠0) (e : ∀ j,rows j (A c)=pair (v j) c)
    (k : z≠0) (g : v 0=z • t) : Produce s c t true := by
  obtain ⟨I,i,F,h,b⟩ := h
  have r (θ j w) {d : ℂ} (a : F θ j=d • A) :
      ((rows w).comp (F θ j)) c=pair (d • v w) c := by
    rw [LinearMap.comp_apply,a,LinearMap.smul_apply,map_smul,e,left_pair]
  have t0 (θ j) {d : ℂ} (a : F θ j=d • A) :
      ((rows 0).comp (F θ j)) c=(d*z) • pair t c := by
    rw [r _ _ _ a,g,smul_smul,left_pair]
  refine ⟨I×Z,inferInstance,_,univ ×ˢ {0},h.seq (.free .read),?_,fun θ => ⟨?_,?_⟩⟩
  · rintro _ θ ⟨j,w⟩;obtain ⟨d,a⟩ := b θ j;exact ⟨_,r θ j w a⟩
  · rintro ⟨j,w⟩ q
    have l : w=0 := mem_singleton.mp (mem_product.mp q).2
    subst w;obtain ⟨d,a⟩ := b θ j;exact ⟨_,t0 _ _ a⟩
  obtain ⟨j,l⟩ := h.exists_record θ n
  obtain ⟨d,a⟩ := b θ j
  have nd : d≠0 := fun f => l (by rw [a,f,zero_smul];rfl)
  exact ⟨(j,0),by simp,by rw [t0 _ _ a];exact smul_ne_zero (mul_ne_zero nd k) (pair_ne u n)⟩

end
end Synthesis
#print axioms Synthesis.flag_gate
#print axioms Synthesis.read_success
#print axioms Synthesis.flag_injection
