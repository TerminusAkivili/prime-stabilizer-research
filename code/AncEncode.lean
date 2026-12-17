import AncModes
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
namespace Ancilla
local notation "𝔽" => ZMod p
local notation "χ" => ZMod.stdAddChar
open Matrix
variable {σ : ZMod p → (K p →+* ℂ)}

variable {x y : K p}

theorem encode_one (σ : 𝔽 → (K p →+* ℂ)) : Encoded (p:=p) σ 1 :=
  encode_shift (p:=p) 0 1 (by simp)

theorem encode_inv (σ : 𝔽 → (K p →+* ℂ)) : Encoded (p:=p) σ (p:K p)⁻¹ := by
  obtain ⟨C,r,h⟩ := encode_one σ
  refine ⟨(p:ℂ)⁻¹ • C,fun i j => (localRing p).mul_mem (local_inv p) (r i j),fun t => ?_⟩
  by_cases e : t=0 <;> simp [Matrix.smul_mulVec,h,e]

theorem Encoded.add (a : Encoded (p:=p) σ x) (b : Encoded (p:=p) σ y) : Encoded (p:=p) σ (x+y) := by
  obtain ⟨C,r,h⟩ := a
  obtain ⟨D,s,k⟩ := b
  refine ⟨C+D,fun i j => (localRing p).add_mem (r i j) (s i j),fun t => ?_⟩
  by_cases e : t=0 <;> simp [Matrix.add_mulVec,h,k,e,add_smul]

theorem Encoded.neg (a : Encoded (p:=p) σ x) : Encoded (p:=p) σ (-x) := by
  obtain ⟨C,r,h⟩ := a
  refine ⟨-C,fun i j => (localRing p).neg_mem (r i j),fun t => ?_⟩
  by_cases e : t=0 <;> simp [Matrix.neg_mulVec,h,e]

theorem Encoded.mul (a : Encoded (p:=p) σ x) (b : Encoded (p:=p) σ y) : Encoded (p:=p) σ (x*y) := by
  obtain ⟨C,r,h⟩ := a
  obtain ⟨D,s,k⟩ := b
  refine ⟨C*D,fun i j =>
    (localRing p).sum_mem fun l _ => (localRing p).mul_mem (r i l) (s l j),fun t => ?_⟩
  rw [← Matrix.mulVec_mulVec,k]
  by_cases e : t=0
  · simp [e]
  rw [if_neg e,Matrix.mulVec_smul,h,if_neg e,if_neg e,map_mul,smul_smul,mul_comm]

theorem encode (r : ∀ t : 𝔽,t≠0 → σ t ⟨root p,root_K p⟩=χ t)
    (h : z∈ringP p) : ∃ x : K p,x.val=z ∧ Encoded (p:=p) σ x := by
  induction h using Subring.closure_induction with
  | mem x e =>
    rcases e with rfl|t
    · exact ⟨⟨_,root_K p⟩,rfl,encode_shift (p:=p) 1 _ (fun t g => by rw [one_mul];exact r t g)⟩
    rw [Set.mem_singleton_iff] at t
    exact ⟨_,by rw [t,Subfield.coe_inv];exact congrArg Inv.inv (map_natCast (K p).subtype p),
      encode_inv σ⟩
  | zero => exact ⟨0,rfl,0,fun _ _ => (localRing p).zero_mem,by simp⟩
  | one => exact ⟨1,rfl,encode_one σ⟩
  | add _ _ _ _ a b =>
    obtain ⟨x,rfl,u⟩ := a
    obtain ⟨y,rfl,v⟩ := b
    exact ⟨_,rfl,u.add v⟩
  | neg _ _ a =>
    obtain ⟨x,rfl,u⟩ := a
    exact ⟨_,rfl,u.neg⟩
  | mul _ _ _ _ a b =>
    obtain ⟨x,rfl,u⟩ := a
    obtain ⟨y,rfl,v⟩ := b
    exact ⟨_,rfl,u.mul v⟩

end Ancilla

end
end Synthesis
#print axioms Synthesis.Ancilla.encode
