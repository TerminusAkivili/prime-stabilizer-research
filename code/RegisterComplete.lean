import RegisterGram
open Finset RankTransfer ComplexConjugate
namespace RegisterPath
noncomputable section
variable {V A : Type} [Fintype V] [Fintype A]

def start (v : A → ℂ) (hv : bracket v v = 1) :
    Full V A 0 (fun _ => v) where
  R := Empty
  ok _ := v
  bad _ := 0
  diagonal _ := rfl
  gram _ _ := by simp [hv,show bracket (0 : Empty → ℂ) 0 = 0 by simp [bracket]]

def initial (V : Type) [Fintype V] : Full V V 1 (fun f => f) where
  R := Empty
  ok f := f 0
  bad _ := 0
  diagonal _ := rfl
  gram _ _ := by simp [show bracket (0 : Empty → ℂ) 0 = 0 by simp [bracket]]

open scoped Classical in
def e0 (A : Type) [Zero A] (a : A) : ℂ := if a=0 then 1 else 0

theorem at_zero [Zero A] (f : A → ℂ) : bracket (e0 A) f = f 0 := by
  classical
  simp [bracket,e0,apply_ite conj]

theorem at_flat [Nonempty A] (f : A → ℂ) :
    bracket (fun _ => normal A) f = normal A * ∑ i, f i := by
  simp [bracket,normal,mul_sum]

variable {p : ℕ} [Fact p.Prime] [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup A] [Module (ZMod p) A]

theorem complete {n : ℕ} {g : (V → ℂ) → A → ℂ} (b : Steps p V n g) :
    Nonempty (Full V A n g) := by
  induction b with
  | input => exact ⟨initial V⟩
  | @uniform A _ _ _ => exact ⟨start _ (level A)⟩
  | zero =>
    refine ⟨start _ ?_⟩
    simp [bracket,apply_ite conj]
  | parallel _ _ ih jh =>
    obtain ⟨X⟩ := ih
    obtain ⟨Y⟩ := jh
    exact ⟨parallel X Y⟩
  | @shift A B _ _ _ _ _ _ m g L _ _ ih =>
    obtain ⟨X⟩ := ih
    refine ⟨next X (fun v (z : A × B) => v (z.1,z.2+L z.1)) ?_⟩
    intro v w
    simp only [bracket,Fintype.sum_prod_type]
    exact sum_congr rfl (fun i _ =>
      Equiv.sum_comp (Equiv.addRight (L i)) (fun b => conj (v (i,b))*w (i,b)))
  | phase x y _ _ _ ih =>
    obtain ⟨X⟩ := ih
    refine ⟨next X (fun v z => ZMod.stdAddChar (x z*y z)*v z) ?_⟩
    intro v w
    unfold bracket
    refine sum_congr rfl (fun i _ => ?_)
    rw [map_mul,mul_mul_mul_comm,Complex.conj_mul',AddChar.norm_apply]
    simp
  | @select A B _ _ _ _ _ _ m g _ ih =>
    obtain ⟨X⟩ := ih
    have ht : bracket (e0 B) (e0 B) = 1 := by rw [at_zero]; simp [e0]
    simpa only [at_zero] using (show Nonempty _ from ⟨take X _ ht⟩ :
      Nonempty (Full V A m (fun f a => bracket (e0 B) (fun b => g f (a,b)))))
  | @erase A B _ _ _ _ _ _ m g _ ih =>
    obtain ⟨X⟩ := ih
    have t : Nonempty (Full V A m (fun f a =>
      bracket (fun _ => normal B) (fun b => g f (a,b)))) := ⟨take X _ (level B)⟩
    simpa only [at_flat] using t

end
end RegisterPath
#print axioms RegisterPath.complete
