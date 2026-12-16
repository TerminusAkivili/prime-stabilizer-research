/- A typed calculus of unnormalized postselections. The natural number counts
   occurrences of the input in products, not summation terms. -/
import BlockReduction
open PrimeFourier Chirp AffinePhase Finset SquareGraph DirectFilter

namespace Postselect
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {V : Type} [AddCommGroup V] [Module (ZMod p) V]
variable {A : Type} [AddCommGroup A] [Module (ZMod p) A]

def Form (u : A → (ZMod p)) : Prop :=
  ∀ x y : A, ∀ t : (ZMod p), u (t • x + (1-t) • y) = t*u x + (1-t)*u y

/-- Each constructor represents a physical rule up to an overall fixed nonzero
    scale. The argument A consists of the registers not yet summed out. -/
inductive Branch (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V] :
    {A : Type} → [AddCommGroup A] → [Module (ZMod p) A] → ℕ → ((V → ℂ) → A → ℂ) → Prop
  | read {A : Type} [AddCommGroup A] [Module (ZMod p) A] (o u h : V)
      (x y : A → (ZMod p)) (hx : Form x) (hy : Form y) :
      Branch p V 1 (fun f a => f (o + x a • u + y a • h))
  | phase {A : Type} [AddCommGroup A] [Module (ZMod p) A] {n : ℕ} {g : (V → ℂ) → A → ℂ}
      (x y : A → (ZMod p)) (hx : Form x) (hy : Form y) (b : Branch p V n g) :
      Branch p V n (fun f a => ZMod.stdAddChar (x a * y a) * g f a)
  | check {A : Type} [AddCommGroup A] [Module (ZMod p) A] {n : ℕ} {g : (V → ℂ) → A → ℂ}
      (x y : A → (ZMod p)) (hx : Form x) (hy : Form y) (b : Branch p V n g) :
      Branch p V n (fun f a => if x a = y a then g f a else 0)
  | tensor {A : Type} [AddCommGroup A] [Module (ZMod p) A] {m n : ℕ}
      {g h : (V → ℂ) → A → ℂ} (b : Branch p V m g) (c : Branch p V n h) :
      Branch p V (m+n) (fun f a => g f a * h f a)
  | family {A : Type} [AddCommGroup A] [Module (ZMod p) A] {n : ℕ}
      (S : Finset (ZMod p)) (g : (ZMod p) → (V → ℂ) → A → ℂ) (b : ∀ j, Branch p V n (g j)) :
      Branch p V (S.card * n) (fun f a => ∏ j ∈ S, g j f a)
  | contract {A B : Type} [AddCommGroup A] [Module (ZMod p) A]
      [AddCommGroup B] [Module (ZMod p) B] [Fintype B] {n : ℕ}
      (g : (V → ℂ) → (A × B) → ℂ) (b : Branch p V n g) :
      Branch p V n (fun f a => ∑ y, g f (a,y))

theorem lift_left {B : Type} [AddCommGroup B] [Module (ZMod p) B]
    (u : A → (ZMod p)) (hu : Form u) : Form (fun a : A × B => u a.1) :=
  fun x y t => hu x.1 y.1 t

theorem form_const (b : (ZMod p)) : Form (fun _ : A => b) := by
  intro x y t
  ring

theorem lift_right : Form (fun a : A × (ZMod p) => a.2) := by
  intro x y t
  rfl

theorem input_test (i : Tests p V) (X : A → (ZMod p)) (hx : Form X) :
    Branch p V 1 (fun f a => project f i (X a)) := by
  rcases i with ⟨o,h⟩ | ⟨o,u,h,b,c⟩
  · simpa only [project,line,zero_smul,add_zero] using
      Branch.read o h h (fun _ : A => (0:(ZMod p))) X (form_const 0) hx
  · let Y (a : A × (ZMod p)) := a.2
    let Z (a : A × (ZMod p)) := -(b*a.2+c)
    have hz : Form Z := by
      intro x y t
      dsimp [Z]
      ring
    have t := Branch.phase Z Y hz lift_right (Branch.read o u h _
      Y (lift_left X hx) lift_right)
    have e (t : (ZMod p)) : -(b*t+c)*t = -(b*t^2+c*t) := by ring
    simpa only [project,plane,Z,Y,e] using Branch.contract _ t

theorem chirped (i : Tests p V) (b : (ZMod p)) (X : A → (ZMod p)) (hx : Form X) :
    Branch p V 1 (fun f a => vector ZMod.stdAddChar (project f i) b (X a)) := by
  let Y (a : A × (ZMod p)) := a.2
  have hy : Form (fun a : A × (ZMod p) => Y a * b) := by
    intro x y t
    dsimp [Y]
    ring
  have t := Branch.phase Y _ lift_right (lift_left X hx)
    (Branch.phase Y (fun a => Y a * b) lift_right hy (input_test i Y lift_right))
  simpa only [vector,four,squarePhase,Y,← mul_assoc,← sq] using Branch.contract _ t


def bin (i : Tests p V) (b : (ZMod p)) (k : (ZMod p) → (ZMod p)) (t : (ZMod p) → (ZMod p) → (ZMod p)) (f : V → ℂ) :=
  binaryFilter ZMod.stdAddChar (vector ZMod.stdAddChar (project f i) b) k t

theorem filtered (i : Tests p V) (b : (ZMod p)) (k : (ZMod p) → (ZMod p)) (t : (ZMod p) → (ZMod p) → (ZMod p))
    (X : A → (ZMod p)) (hx : Form X) :
    Branch p V ((p-2)*p) (fun f a => bin i b k t f (X a)) := by
  let S := (univ.erase (0:(ZMod p))).erase 1
  let G (r : (ZMod p)) (f : V → ℂ) (a : A) :=
    test ZMod.stdAddChar (vector ZMod.stdAddChar (project f i) b) r (k r) (t r) (X a)
  have hs : S.card=p-2 := by
    dsimp [S]
    rw [card_erase_of_mem (by simp),card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
    omega
  rw [← hs]
  refine Branch.family S G ?_
  intro r
  let v (j : (ZMod p)) (a : A × (ZMod p)) := a.2+j+t r j*(X a.1-r)
  have hv (j : (ZMod p)) : Form (v j) := by
    intro x y w
    dsimp [v]
    rw [hx]
    ring
  let H (j : (ZMod p)) (f : V → ℂ) (a : A × (ZMod p)) :=
    vector ZMod.stdAddChar (project f i) b (v j a)
  have h := Branch.family univ H (fun j => chirped i b _ (hv j))
  have m := Branch.phase _ _ lift_right (form_const (k r)) h
  simpa only [G,test,PrimeWitness.direct,H,v,card_univ,ZMod.card,mul_one] using Branch.contract _ m

theorem linear_sum (c : (ZMod p) → (ZMod p)) :
    Form (fun a : A × ((ZMod p) → (ZMod p)) => ∑ i, c i*a.2 i) := by
  intro x y t
  dsimp
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem squared (i : Tests p V) (b : (ZMod p)) (k : (ZMod p) → (ZMod p)) (t : (ZMod p) → (ZMod p) → (ZMod p))
    (X Y : A → (ZMod p)) (hx : Form X) (hy : Form Y) :
    Branch p V (p*((p-2)*p)) (fun f a => graph (bin i b k t f) (X a) (Y a)) := by
  let G (j : (ZMod p)) (f : V → ℂ) (a : A × ((ZMod p) → (ZMod p))) := bin i b k t f (a.2 j)
  have h := Branch.family univ G (fun j => filtered i b k t (fun a : A × ((ZMod p) → (ZMod p)) => a.2 j)
    (by intro x y r; rfl))
  have c := Branch.check _ _ (linear_sum (fun i : (ZMod p) => i^2)) (lift_left Y hy) h
  have d := Branch.check _ _ (linear_sum (fun i : (ZMod p) => i)) (lift_left X hx) c
  have e := Branch.check _ _ (linear_sum (fun _ : (ZMod p) => (1:(ZMod p)))) (form_const 1) d
  simpa only [G,graph,one_mul,ite_and,card_univ,ZMod.card] using Branch.contract _ e

end
end Postselect

