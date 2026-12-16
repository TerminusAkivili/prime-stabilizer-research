/- Compile the unnormalized recipes into normalized elementary paths. -/
import RegisterPath
open Postselect Finset
namespace RegisterPath
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
variable {A : Type} [AddCommGroup A] [Module (ZMod p) A] [Fintype A]

def Builds (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] {A : Type} [AddCommGroup A] [Module (ZMod p) A] [Fintype A]
    (n : ℕ) (g : (V → ℂ) → A → ℂ) :=
  ∃ c : ℂ, c ≠ 0 ∧ Steps p V n (fun f a => c * g f a)

theorem pointwise {m n : ℕ} {g h : (V → ℂ) → A → ℂ}
    (u : Builds p V m g) (v : Builds p V n h) :
    Builds p V (m+n) (fun f a => g f a * h f a) := by
  obtain ⟨c,pc,b⟩ := u
  obtain ⟨d,pd,r⟩ := v
  refine ⟨c*d,mul_ne_zero pc pd,?_⟩
  have j := Steps.select (Steps.shift (fun x : A => x) (by intro x y t; rfl)
    (Steps.parallel b r))
  simpa only [zero_add, mul_mul_mul_comm c _ d _] using j

omit [Fintype A] in
theorem to_steps {n : ℕ} {g : (V → ℂ) → A → ℂ}
    (b : Branch p V n g) : ∀ [Fintype A], Builds p V n g := by
  induction b with
  | @read A _ _ o u h x y hx hy =>
    intro fa
    let L := fun z : A => o + x z • u + y z • h
    have ha : Aff p L := by
      intro z w t
      dsimp [L]
      rw [hx,hy,add_smul,add_smul,mul_smul,mul_smul,mul_smul,mul_smul]
      simp only [smul_add,sub_smul,one_smul]
      abel
    refine ⟨normal A,normal_ne A,?_⟩
    have j := Steps.select (Steps.shift L ha
      (Steps.parallel (Steps.uniform (A:=A)) (Steps.input (p:=p) (V:=V))))
    simpa only [L,zero_add,Nat.zero_add] using j
  | phase x y hx hy _ ih =>
    intro fa
    obtain ⟨c,pc,h⟩ := ih
    refine ⟨c,pc,?_⟩
    simpa only [mul_left_comm _ c] using Steps.phase x y hx hy h
  | @check A _ _ n g x y hx hy _ ih =>
    intro fa
    obtain ⟨c,pc,h⟩ := ih
    have aff : Aff p (fun a => x a - y a) := by
      intro z w t
      simp only [hx z w t,hy z w t,smul_eq_mul]
      ring
    refine ⟨c,pc,?_⟩
    have k := Steps.select (Steps.shift _ aff (Steps.parallel h Steps.zero))
    simpa only [zero_add,sub_eq_zero,mul_ite,mul_one,mul_zero,Nat.add_zero] using k
  | tensor _ _ ih jh => intro fa; exact pointwise ih jh
  | @family A _ _ n S g _ ih =>
    intro fa
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [card_empty,Nat.zero_mul,prod_empty]
      refine ⟨normal A,normal_ne A,?_⟩
      simpa only [mul_one] using (Steps.uniform (A:=A) (p:=p) (V:=V))
    | @insert a s ha js =>
      simp only [card_insert_of_notMem ha,Nat.add_mul,Nat.one_mul,prod_insert ha,
        Nat.add_comm (s.card*n)]
      exact pointwise (ih a) js
  | @contract A B _ _ _ _ _ n g _ ih =>
    intro fa
    obtain ⟨c,pc,h⟩ := ih
    refine ⟨normal B*c,mul_ne_zero (normal_ne B) pc,?_⟩
    simpa only [← mul_sum,mul_assoc] using Steps.erase h

end
end RegisterPath
#print axioms RegisterPath.to_steps
