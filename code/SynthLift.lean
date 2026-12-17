import SynthSim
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
variable {P Q : Type} [AddCommGroup P] [Fintype P] [AddCommGroup Q] [Fintype Q]
    {a : P → ℂ} {b : Q → ℂ}

theorem Sim.first (h : Sim s F a) (Q : Type) [AddCommGroup Q] [Fintype Q] :
    ∃ (H : s.Θ → I → Op (X×P×Q) (Y×P×Q)) (v : I → P → ℂ), Raw s H ∧
      (∀ i,v i≠0) ∧ ∀ θ i f b,H θ i (pair f (pair a b))=pair (F θ i f) (pair (v i) b) := by
  obtain ⟨H,v,h,n,r⟩ := h
  have t := ((h.side (Z:=Q)).before (Direct.wire _
    (AddEquiv.prodAssoc : (X×P)×Q ≃+ X×P×Q).symm)).after
    (Direct.wire _ (AddEquiv.prodAssoc : (Y×P)×Q ≃+ Y×P×Q))
  refine ⟨_,v,t,n,fun θ i f w => ?_⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,wire_unassoc,extend_pair,r,wire_assoc]

theorem Sim.second (h : Sim s F b) (P : Type) [AddCommGroup P] [Fintype P] :
    ∃ (H : s.Θ → I → Op (X×P×Q) (Y×P×Q)) (v : I → Q → ℂ), Raw s H ∧
      (∀ i,v i≠0) ∧ ∀ θ i f a,H θ i (pair f (pair a b))=pair (F θ i f) (pair a (v i)) := by
  obtain ⟨H,v,h,n,r⟩ := h
  have t := ((h.side (Z:=P)).before
    ((Direct.wire _ (AddEquiv.prodAssoc : (X×P)×Q ≃+ X×P×Q).symm).seq
      (Direct.wire _ (flipTail X P Q)))).after
    ((Direct.wire _ (flipTail Y Q P)).seq
      (Direct.wire _ (AddEquiv.prodAssoc : (Y×P)×Q ≃+ Y×P×Q)))
  refine ⟨_,v,t,n,fun θ i f w => ?_⟩
  simp only [LinearMap.comp_apply,wire_unassoc,wire_flip,extend_pair,r,wire_assoc]

theorem Sim.padLeft (h : Sim s F b) (n : a≠0) : Sim s F (pair a b) := by
  obtain ⟨K,u,d,l,z⟩ := h.second P
  exact ⟨_,fun i => pair a (u i),d,fun i => pair_ne n (l i),fun θ i f => z θ i f a⟩

theorem Sim.padRight (h : Sim s F a) (n : b≠0) : Sim s F (pair a b) := by
  obtain ⟨K,u,d,l,z⟩ := h.first Q
  exact ⟨_,fun i => pair (u i) b,d,fun i => pair_ne (l i) n,fun θ i f => z θ i f b⟩

variable {M : I → Type} [∀ i,Fintype (M i)] {K : ∀ i,s.Θ → M i → Op Y Z}

theorem Sim.adapt (h : Sim s F a) (k : ∀ i,Sim s (K i) b) :
    Sim s (fun θ (l : Σ i,M i) => (K l.1 θ l.2).comp (F θ l.1)) (pair a b) := by
  obtain ⟨H,v,h,n,r⟩ := h.first Q
  choose U w u m d using (fun i => (k i).second P)
  refine ⟨_,fun l => pair (v l.1) (w l.1 l.2),h.adapt (G:=U) u,
    fun l => pair_ne (n _) (m _ _),fun θ l f => ?_⟩
  rw [LinearMap.comp_apply,r,d];rfl

end
end Synthesis
#print axioms Synthesis.Sim.adapt
