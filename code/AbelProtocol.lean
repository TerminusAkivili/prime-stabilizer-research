import AbelOutputs
import AbelGives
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

namespace Protocol
def discard (f : X → ℂ) (n : ℕ) : Protocol d γ f n (mass f) := by
  let A : Channel X Unit (fun _ => X × Unit) :=
    Channel.turn (Clifford.rename AddEquiv.prodUnique.symm)
  let D := A.bind (L:=fun _ => X) (W:=fun _ _ => Unit) (fun _ => Channel.read X Unit)
  exact ⟨_,_,D,fun _ => 0,fun _ => Nat.zero_le _,fun i => CubicOut.scalar _,
    by simpa only [reward,Nat.cast_zero,neg_zero,zero_mul,exp_zero,mul_one] using
      D.total.total f⟩

def cube (p : ℕ) [Fact p.Prime] (h : p∣d) : Protocol d γ (Planar.cubicUnit p) 1 (exp (-γ)) := by
  let D := Channel.turn (Clifford.rename (AddEquiv.refl (Triple p)))
  refine ⟨Unit,fun _ => Triple p,D,fun _ => 1,fun _ => le_rfl,
    fun _ => CubicOut.cube p h,?_⟩
  rw [Fintype.sum_unique]
  change reward γ (Planar.cubicUnit p) 1=_
  rw [reward,Planar.unit_cubic,Nat.cast_one,neg_one_mul,one_mul]

def raise (r : Protocol d γ f n a) (h : n≤k) : Protocol d γ f k a :=
  ⟨r.I,r.W,r.D,r.M,fun i => (r.cap i).trans h,r.final,r.moment⟩

def scale (r : Protocol d γ f n a) (c : ℂ) : Protocol d γ (c • f) n (‖c‖^2*a) := by
  refine ⟨r.I,r.W,r.D,r.M,r.cap,fun i => ?_,?_⟩
  · rw [map_smul];exact (r.final i).scale c
  conv_rhs => rw [← r.moment]
  simp only [map_smul,reward,mass_scale,mul_assoc,mul_sum]

def thenDo (D : Channel X J V) (m : J → ℝ)
    (s : ∀ j,Protocol d γ (D.run j f) n (m j)) : Protocol d γ f n (∑ j,m j) := by
  let C := D.bind (L:=fun i => (s i).I) (W:=fun i => (s i).W) (fun i => (s i).D)
  refine ⟨_,_,C,fun t => (s t.1).M t.2, fun t => (s t.1).cap t.2,
    fun t => (s t.1).final t.2,?_⟩
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => (s i).moment

end Protocol

def Channel.tandem {K : Type} [Fintype K] {W : K → Type}
    [∀ i,AddCommGroup (W i)] [∀ i,Fintype (W i)] (D : Channel X J V) (E : Channel Y K W) :
    Channel (X × Y) (Σ _ : J, Σ _ : Unit, K) (fun t => W t.2.2 × V t.1) :=
  (D.withSide Y).bind (L:=fun _ => Σ _ : Unit,K)
    (W:=fun i t => W t.2 × V i) (fun i =>
      (Channel.turn (Clifford.rename (AddEquiv.prodComm : V i × Y ≃+ Y × V i))).bind
        (L:=fun _ => K) (W:=fun _ k => W k × V i) (fun _ => E.withSide (V i)))

theorem Channel.tandem_run {K : Type} [Fintype K] {W : K → Type}
    [∀ i,AddCommGroup (W i)] [∀ i,Fintype (W i)] (D : Channel X J V) (E : Channel Y K W)
    (f : X → ℂ) (u : Y → ℂ) (t : Σ _ : J, Σ _ : Unit, K) :
    (D.tandem E).run t (pair f u) = pair (E.run t.2.2 u) (D.run t.1 f) := by
  let S : V t.1 × Y ≃+ Y × V t.1 := AddEquiv.prodComm
  change extendOp (E.run t.2.2) ((Clifford.rename S).map
    (extendOp (D.run t.1) (pair f u)))=_
  rw [side_pair]
  have e : (Clifford.rename S).map (pair (D.run t.1 f) u) = pair u (D.run t.1 f) :=
    funext fun _ => mul_comm _ _
  rw [e,side_pair]

end
end AbelPauli
#print axioms AbelPauli.Protocol.thenDo
#print axioms AbelPauli.Channel.tandem_run
