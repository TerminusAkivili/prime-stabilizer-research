import AbelProtocol
import AbelUniform
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
open Real Postselect
variable {d n k p : ℕ} {γ a b : ℝ} {J : Type} [Fintype J]
    {V : J → Type} [∀ j,AddCommGroup (V j)] [∀ j,Fintype (V j)]

omit [AddCommGroup X] [AddCommGroup Y] in
theorem reward_pair (f : X → ℂ) (u : Y → ℂ) (n k : ℕ) (γ : ℝ) :
    reward γ (pair u f) (k+n) = reward γ f n * reward γ u k := by
  rw [reward,reward,reward,mass_pair,Nat.cast_add,neg_add,add_mul,exp_add]
  ring

def Protocol.tensor {u : Y → ℂ} (r : Protocol d γ f n a) (s : Protocol d γ u k b) :
    Protocol d γ (pair f u) (n+k) (a*b) := by
  let C := r.D.tandem s.D
  refine ⟨_,_,C,fun t => s.M t.2.2+r.M t.1,?_,?_,?_⟩
  · intro t
    exact (Nat.add_le_add (s.cap _) (r.cap _)).trans_eq (Nat.add_comm _ _)
  · intro t
    dsimp only [C]
    rw [Channel.tandem_run]
    exact (s.final _).tensor (r.final _)
  conv_rhs => rw [← r.moment,← s.moment]
  simp only [C,Fintype.sum_sigma,Fintype.sum_unique,Channel.tandem_run,reward_pair,sum_mul_sum]

/-- Compile every derivation, including tensors with different output
register types in different records, to a single finite experiment. -/
theorem Can.realize (h : Can d γ f n a) : Nonempty (Protocol d γ f n a) := by
  induction h with
  | discard f k => exact ⟨Protocol.discard f k⟩
  | unit p h => exact ⟨Protocol.cube p h⟩
  | raise _ h ih => exact ⟨(Classical.choice ih).raise h⟩
  | scale _ c ih => exact ⟨(Classical.choice ih).scale c⟩
  | tensor _ _ ih ik => exact ⟨(Classical.choice ih).tensor (Classical.choice ik)⟩
  | process D m _ ih => exact ⟨Protocol.thenDo D m (fun i => Classical.choice (ih i))⟩

theorem can_iff : Can d γ f n a ↔ Nonempty (Protocol d γ f n a) :=
  ⟨Can.realize,fun h => (Classical.choice h).valid⟩

theorem Exec.converts {A : ∀ i, Op X (V i)} (e : Exec A)
    (M : J → ℕ) (cap : ∀ j, M j≤n) (out : ∀ j,CubicOut d (A j f) (M j)) :
    Can d γ f n (∑ j,mass (A j f) * exp (-(M j:ℝ)*γ)) :=
  Protocol.valid ⟨J,V,e.realize,M,cap,out,rfl⟩

def values (d : ℕ) (γ : ℝ) (f : X → ℂ) :=
  {b : ℝ | ∃ k : ℕ, 0<k ∧ ∃ m : ℝ, Nonempty (Protocol d γ (copies k f) k m) ∧
    b = -(log m)/(k:ℝ)}

theorem scores_eq (hg : 0<γ) (hf : mass f=1) : scores d γ f = values d γ f := by
  ext b
  constructor
  · rintro ⟨_,_,k,hk,h⟩
    refine ⟨k,hk,_,h.realize,?_⟩
    rw [log_exp]
    have t : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  rintro ⟨k,hk,m,r,rfl⟩
  have h := (Classical.choice r).valid
  obtain ⟨e,t⟩ := h.bounds hg
  rw [mass_copies,hf,one_pow,mul_one] at e
  rw [mass_copies,hf,one_pow] at t
  have hp := (exp_pos _).trans_le e
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  refine ⟨div_nonneg (neg_nonneg.mpr (log_nonpos hp.le t)) kp.le,?_,k,hk,?_⟩
  · rw [div_le_iff₀ kp]
    have z := log_le_log (exp_pos _) e
    rw [log_exp] at z;linarith
  rw [show -(k:ℝ)*(-log m/(k:ℝ))=log m by field_simp,exp_log hp]
  exact h

theorem physical_conversion (hd : 2≤d) (hg : 0<γ) :
    ∃ c : ℝ, 0<c ∧ ∀ (X : Type) [AddCommGroup X] [Fintype X], (∀ x:X,d • x=0) →
      ∀ f : X → ℂ, mass f=1 → c*dist f ≤ sSup (values d γ f) := by
  obtain ⟨c,hc,e⟩ := uniform_conversion hd hg
  exact ⟨c,hc,fun _ _ _ h _ hf => by rw [← scores_eq hg hf]; exact e _ h _ hf⟩

end
end AbelPauli
#print axioms AbelPauli.can_iff
#print axioms AbelPauli.scores_eq
#print axioms AbelPauli.physical_conversion
