import AbelDescent
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
open Real Descent
variable {d n p b : ℕ} {γ δ a t : ℝ}
variable (hd : 2≤d) (hg : 0<γ)

theorem small_multiples (h : ∀ x:X,d • x=0) :
    Fintype.card (multiples d X) ≤ 1 := by
  apply Fintype.card_le_one_iff.mpr
  rintro ⟨_,x,rfl⟩ ⟨_,z,rfl⟩
  exact Subtype.ext ((h x).trans (h z).symm)

def toSample (h : ∀ x:X,d • x=0) (hf : mass f=1) : Sample d d 1 :=
  ⟨X,f,hf,small_multiples h,h⟩

def Sample.tensor (v : Sample d d 1) (k : ℕ) : Sample d d 1 :=
  toSample (X:=Fin k → v.X) (fun x => funext fun j => v.torsion (x j))
    (f:=copies k v.f) (by rw [mass_copies,v.unit,one_pow])

def repeat_all : Repetition (family hd hg d 1) γ where
  Y v := yieldOf d hg v.unit
  value _ := rfl
  tensor := Sample.tensor
  gap v k _ := by
    change Sample d d 1 at v
    change 1-(1-alpha (copies k v.f)) = (1-(1-alpha v.f))^k
    rw [sub_sub_cancel,sub_sub_cancel,alpha_copies]
  regroup v k hk n m h := by
    change Sample d d 1 at v
    change Can d γ (copies n (copies k v.f)) n m at h
    exact (Can.flatten h).raise (le_mul_of_one_le_left (Nat.zero_le _) hk)

include hd hg in
/-- Composite Theorem 5.1. No spectral, rank or dimension input. -/
theorem uniform_conversion :
    ∃ c : ℝ, 0<c ∧ ∀ (X : Type) [AddCommGroup X] [Fintype X], (∀ x:X,d • x=0) →
      ∀ f : X → ℂ, mass f=1 → c*dist f ≤ rate d γ f := by
  obtain ⟨c,hc,k⟩ := uniform_rate (separation hd hg d (by omega) 1) (repeat_all hd hg)
  exact ⟨c,hc,fun _ _ _ h _ u => k (toSample h u)⟩

omit [Fintype Y] in
theorem Reading.order {s : X →+ Y} (h : Reading s n p b) :
    Fintype.card (multiples (p*n) X) ≤ b := by
  obtain ⟨B,k,t⟩ := h.bound
  have hle : multiples (p*n) X ≤ B := by
    intro x e
    obtain ⟨y,rfl⟩ := (mem_multiples _ _).mp e
    rw [mul_comm,mul_smul]
    exact t _ (by rw [map_nsmul,h.torsion])
  exact (Fintype.card_le_of_injective (AddSubgroup.inclusion hle)
    (AddSubgroup.inclusion_injective _)).trans k

/-- Finite, uniform form of Lemma 6.1, valid also on partially
constrained states. The order allowance is uniform in the section. -/
theorem large_sector (hp : 0<p) (b : ℕ) (ha : 0<a) (ha1 : a≤1)
    (rec : ∀ k, Separated (family hd hg n k)) {ε : ℝ} (he : 0<ε) :
    ∃ c : ℝ, 0<c ∧ ∀ (X Y : Type) [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
       (s : X →+ Y), Reading s n p b → (∀ x:X,d • x=0) → ∀ f : X → ℂ, mass f=1 →
       (∃ i, 2*a≤prob s f i) → ε≤1-alpha f → c≤rate d γ f := by
  let U := family hd hg (p*n) b
  obtain ⟨c,hc,r⟩ := bounded_tail (U:=U) (rec (allowance p b a)) ha ha1
    (overhead_pos hg) (ε/8) (by positivity)
  refine ⟨c,hc,?_⟩
  intro X Y _ _ _ _ s hs hx f hf h hu
  obtain ⟨i,hi⟩ := h
  let v : Sample d (p*n) b := ⟨X,f,hf,hs.order,hx⟩
  obtain ⟨q⟩ := make_tests hd hg hp hs hx hf ha hi U v rfl rfl
  refine r v (law s hf) i hi q ?_
  change ε/8≤dist f
  linarith [(metric hd hx hf).2]

end
end AbelPauli
#print axioms AbelPauli.uniform_conversion
#print axioms AbelPauli.large_sector
