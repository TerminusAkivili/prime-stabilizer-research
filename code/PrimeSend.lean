import AbelPrime
import AbelBellRead
open Finset RankTransfer RegisterPath Postselect AbelPauli
open scoped Classical
namespace PrimeCircuit
noncomputable section
variable {p n m : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module (ZMod p) X] [Module (ZMod p) Y] [Module (ZMod p) Z]

theorem odd_scalar (odd : p≠2) : (2:F)≠0 := by
  intro e
  have h : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 _).mp (by simpa using e)
  exact odd (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left (Fact.out:p.Prime).ne_one)

theorem live_kernel (odd : (2:F)≠0) {K : X × Y → ℂ} (g : Gauss.Form p K) (h : kernel K≠0) :
    Live (kernel K) := by
  refine ⟨safe_kernel (from_prime (p:=p) (g.to_ray odd ?_)),h⟩
  intro e
  apply h
  ext f y
  simp [kernel,e]

/-- An actual record of an elementary stabilizer schedule, or
an identically zero kernel which may be rejected immediately. -/
theorem transfer (odd : p≠2) (s : Plan p X) :
    ∃ (B : Op (Inputs p X) (Triple p)) (c : ℂ), c≠0 ∧
      (AbelPauli.Branch p B ∨ B=0) ∧ ∀ f, B (copies (count p) f)=c • play s f := by
  have t := odd_scalar odd
  obtain ⟨K,g,k⟩ := Fidelity.kernels t s
  have r (f : X → ℂ) : kernel K (copies (count p) f)=play s f := k f
  by_cases h : kernel K=0
  · exact ⟨kernel K,1,one_ne_zero,.inr h,fun f => by rw [one_smul,r]⟩
  obtain ⟨c,hc,u⟩ := (live_kernel t g h).postselect (p_torsion p) (p_torsion p)
  exact ⟨c • kernel K,c,hc,.inl u,fun f => by rw [LinearMap.smul_apply,r]⟩

def Success (p : ℕ) [Fact p.Prime] {X : Type}
    (A : Op (Inputs p X) (Triple p)) :=
  ∀ f, ∃ a : ℂ, A (copies (count p) f) = a • Planar.cubicUnit p

theorem correct {s : Plan p X} {B : Op (Inputs p X) (Triple p)}
    {c : ℂ} (odd : p≠2) (h : ∀ f, B (copies (count p) f)=c • play s f) (z : ℂ) :
    Success p (B.comp (z • LinearMap.id)) := by
  intro f
  obtain ⟨t,ht⟩ := (extraction odd).2.2.1 s f
  obtain ⟨a,e⟩ := rescale_cube ht
  exact ⟨z*(c*a),by rw [LinearMap.comp_apply,LinearMap.smul_apply,
    LinearMap.id_apply,map_smul,h,e,smul_smul,smul_smul,mul_assoc]⟩

end
end PrimeCircuit
#print axioms PrimeCircuit.live_kernel
#print axioms PrimeCircuit.transfer
#print axioms PrimeCircuit.correct
