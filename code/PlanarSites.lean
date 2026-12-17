import PlanarNorm
open Finset ComplexConjugate RankTransfer
open scoped BigOperators
namespace Planar
noncomputable section

abbrev Data (F : Type) (m : ℕ) := Fin m → Pair F
abbrev Gate (K E F Z : Type) := F → (K → E) → Z → Kernel (Pair F)
abbrev Program (K E F Z : Type) (m b h : ℕ) :=
  Machine K E (Code F h m) (Fin m → Z) (Controls F h) (Data F m) m b

variable {K E F Z : Type} [Fintype K] [Zero E] [Field F] [Fintype F] [Fintype Z]
    {m b h : ℕ} (s : Schedule K E) (U : Gate K E F Z)

def localWord (e : Word K E m b) (i : Fin m) (k : K) := e (.inl (i,k))

structure Valid (s : Schedule K E) (U : Gate K E F Z) (u : F → Equiv.Perm (Pair F)) : Prop where
  test : s.keep 0 = true
  fixed : ∀ t z, U t 0 z = permK (u t)
  clean : ∀ t w z, (∀ k, s.mark k (w k) = false) →
    ∃ c : ℂ, ∀ x y, U t w z x y = c*permK (u t) x y
  contract : ∀ t w, Contract (U t w) (∏ k, s.rate k (w k))

def program : Program K E F Z m b h := fun c a e q x z =>
  (s.acceptAll e:ℂ) * ∏ i, U (eval (c i) q) (localWord e i) (a i) (x i) (z i)

def segment (c : Code F h m) (a : Pair (Fin m → Z)) (e f : Word K E m b)
    (q : Pair (Controls F h)) (i : Fin m) :=
  cross (U (eval (c i) q.1) (localWord e i) (a.1 i))
    (U (eval (c i) q.2) (localWord f i) (a.2 i))

omit [Fintype K] [Zero E] [Fintype Z] in
theorem segment_prod (c : Code F h m) (a : Pair (Fin m → Z)) (e f : Word K E m b)
    (q : Pair (Controls F h)) (x y : Data F m) :
    join (program s U c a.1 e) (program s U c a.2 f) (q,x,y) =
    (s.acceptAll e:ℂ)*s.acceptAll f * ∏ i, segment U c a e f q i (x i) (y i) := by
  unfold join program
  simp only [map_mul,Complex.conj_ofReal,map_prod,segment,cross]
  rw [Fintype.prod_sum (κ:=fun _ : Fin m => Pair F)
    (fun i z => U (eval (c i) q.1) (localWord e i) (a.1 i) (x i) z *
      conj (U (eval (c i) q.2) (localWord f i) (a.2 i) (y i) z)),mul_sum]
  refine sum_congr rfl ?_
  intro z _
  rw [prod_mul_distrib]
  ring

omit [Fintype K] [Zero E] [Fintype Z] [Field F] in
theorem tensor_mass (U : Fin m → Kernel (Pair F)) :
    (∑ p : Pair (Data F m), ‖∏ i, U i (p.1 i) (p.2 i)‖^2) = ∏ i, frob (U i) := by
  rw [Fintype.sum_prod_type]
  simp only [norm_prod,← prod_pow,frob]
  have e (x : Data F m) :
      (∑ y : Data F m, ∏ i, ‖U i (x i) (y i)‖^2) =
      ∏ i, ∑ y, ‖U i (x i) y‖^2 :=
    (Fintype.prod_sum (κ:=fun _ : Fin m => Pair F) (fun i y => ‖U i (x i) y‖^2)).symm
  simp only [e]
  exact (Fintype.prod_sum (κ:=fun _ : Fin m => Pair F) (fun i x => ∑ y, ‖U i x y‖^2)).symm

omit [Fintype K] [Zero E] [Fintype Z] in
theorem slice_prod (c : Code F h m) (a : Pair (Fin m → Z)) (e f : Word K E m b)
    (q : Pair (Controls F h)) :
    sliceMass (join (program s U c a.1 e) (program s U c a.2 f)) q =
    s.acceptAll e * s.acceptAll f * ∏ i, frob (segment U c a e f q i) := by
  have sq (w : Word K E m b) : ‖(s.acceptAll w:ℂ)‖^2 = s.acceptAll w := by
    rcases s.acc_range w with h|h <;> simp [h]
  rw [← tensor_mass]
  unfold sliceMass
  rw [mul_sum]
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  rw [segment_prod,norm_mul,norm_mul,mul_pow,mul_pow,sq,sq]

theorem avg_sites (g : Fin m → Z → Z → ℝ) :
    (𝔼 a : Pair (Fin m → Z), ∏ i, g i (a.1 i) (a.2 i)) =
    ∏ i, 𝔼 a : Pair Z, g i a.1 a.2 := by
  rw [avg_pair]
  have e (x : Fin m → Z) :
      (𝔼 y : Fin m → Z, ∏ i, g i (x i) (y i)) = ∏ i, 𝔼 y, g i (x i) y :=
    avg_prod (fun i y => g i (x i) y)
  simp only [e]
  rw [avg_prod (fun i x => 𝔼 y, g i x y)]
  exact prod_congr rfl fun i _ => (avg_pair (fun a : Pair Z => g i a.1 a.2)).symm

end
end Planar
#print axioms Planar.slice_prod

