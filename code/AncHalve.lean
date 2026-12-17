import AncParity
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
namespace Ancilla
variable {X Y : Type} {S : Finset X} {i j : X} {q : ℕ} {v u w : X → ℤ}

theorem split_pairs (v : X → ℤ) (a : S.card%2=0) (b : (∑ i∈S,v i^2)%2=0) :
    ∃ w, Halves S v w := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨i,r,j,t,d,e⟩ := partners v h a b
      let U := (S.erase i).erase j
      have l : j∈S.erase i := mem_erase.mpr ⟨Ne.symm d,t⟩
      have k : U ⊂ S := (erase_ssubset l).trans (erase_ssubset r)
      have c : U.card=S.card-1-1 := by rw [show U=(S.erase i).erase j from rfl,
        card_erase_of_mem l,card_erase_of_mem r]
      have q (g : X → ℤ) : ∑ x∈S,g x=g i+g j+∑ x∈U,g x := by
        rw [add_assoc]
        unfold U
        rw [add_sum_erase _ _ l,add_sum_erase _ _ r]
      rw [q] at b
      have u := parity (v i)
      have z := parity (v j)
      obtain ⟨w,y⟩ := ih U k (by omega) (by omega)
      obtain ⟨p,q₁,a₁,a₂,a₃,a₄⟩ := halve (v i) (v j) e
      let f (x : X) := if x=i then p else if x=j then q₁ else w x
      have m (x : X) (r : x∈U) : f x=w x := by
        obtain ⟨v,r⟩ := mem_erase.mp r
        simp [f,v,(mem_erase.mp r).1]
      have g (H : X → ℤ → ℤ) : ∑ x∈S,H x (f x)=H i p+H j q₁+∑ x∈U,H x (w x) := by
        rw [q,show f i=p from if_pos rfl,show f j=q₁ from by simp [f,Ne.symm d]]
        exact congrArg (_ + ·) (sum_congr rfl fun x r => by rw [m x r])
      refine ⟨f,?_⟩
      unfold Halves
      rw [g (fun _ t => t^2),g (fun x t => (t-v x)^2),g (fun _ t => |t|),
        g (fun x t => |t-v x|),q (fun x => v x^2),q (fun x => |v x|)]
      unfold Halves at y
      omega
    rw [not_nonempty_iff_eq_empty.mp h]
    exact ⟨0,by simp [Halves]⟩

end Ancilla

end
end Synthesis
#print axioms Synthesis.Ancilla.split_pairs
