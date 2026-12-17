import QuadraticStack
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
namespace Qubit
open Weyl (Register)
open Complex
variable {d l : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
open Matrix

variable {A : Matrix X X ℂ} {c : X → ℂ}

def coeff (d l : ℕ) (j : Flag d l × Bit) : ℂ :=
  if j.2=0 then amp l else if j.1=none then amp l*surd d else 0

theorem coeff_on (d l : ℕ) (i : Bit) : coeff d l (none,i)=(amp l • ray d) i := by
  simp only [coeff,if_true,Pi.smul_apply,smul_eq_mul,ray,vec]
  split <;> simp

theorem blocks_on (l : ℕ) (t : A *ᵥ c=surd d • c) (j : Flag d l × Bit) :
    blocks d l A j c=coeff d l j • c := by
  unfold blocks coeff
  split_ifs <;> simp [t,smul_smul]

variable [AddCommGroup X] [DecidableEq X]

theorem flag_device (a : Elementary 2 X) (h : Model d A)
    (u : A *ᵥ c=surd d • c) (r : d+1≤2^l) :
    ∃ (k : ℕ) (W : Op X ((Bit × Register 2 k)×Bit×X)) (v : Bit × Register 2 k → Bit → ℂ),
      Gate (cubes 2) W ∧ Preserves W ∧ (∀ j,rows j (W c)=pair (v j) c) ∧
      v 0=amp l • ray d := by
  let J := Flag d l × Bit
  let b : Bit ↪ J := ⟨fun i => (none,i),fun _ _ e => congrArg Prod.snd e⟩
  obtain ⟨k,⟨f⟩⟩ := fit 2 J
  let Z := Bit × Register 2 k
  obtain ⟨j,q⟩ := flag_injection (p:=2) b f 0
  let M : Z×Bit → Op X X := Function.extend j (blocks d l A) 0
  let v (z : Z) (i : Bit) := Function.extend j (coeff d l) 0 (z,i)
  have m : Balanced (V:=fun _ => X) M := padded_balanced j (stack_balanced h r)
  have g : ∀ x,InRing 2 (array (M x)) := pad_mem j (stacked_mem d l h.entries)
  refine ⟨k,flagged M,v,flag_gate (unconditional_two _) a (field_site 2)
    (both (field_site 2) (reg 2 k)) m g,flagged_iso m,fun z => ?_,?_⟩
  · funext ⟨i,x⟩;exact congrFun (pad_eval j (blocks_on l u) (z,i)) x
  funext i
  unfold v
  rw [← q i,j.injective.extend_apply]
  exact coeff_on d l i

end Qubit

end
end Synthesis
#print axioms Synthesis.Qubit.blocks_on
#print axioms Synthesis.Qubit.flag_device
