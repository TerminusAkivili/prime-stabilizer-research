import AbelReader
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
variable {d n b p : ℕ} {γ : ℝ}

/-- At induction exponent n we bound the order of nX. This allows
a bounded extra system and does not impose any tensor condition. -/
structure Sample (d n b : ℕ) where
  X : Type
  [grp : AddCommGroup X]
  [fin : Fintype X]
  f : X → ℂ
  unit : mass f=1
  cap : Fintype.card (multiples n X)≤b
  torsion : ∀ x:X,d • x=0

attribute [instance] Sample.grp Sample.fin

def family (hd : 2≤d) (hg : 0<γ) (n b : ℕ) : Family where
  S := Sample d n b
  dist v := dist v.f
  gap v := 1-alpha v.f
  rate v := rate d γ v.f
  nonneg v := rate_nn d hg v.unit
  range v := dist_range v.unit
  gap_range v := ⟨sub_nonneg.mpr (alpha_le v.unit),sub_le_self _ (alpha_nn v.f)⟩
  factor := gap d
  positive := gap_pos hd
  lower v := (metric hd v.torsion v.unit).1
  upper v := (metric hd v.torsion v.unit).2

theorem base_case (hd : 2≤d) (hg : 0<γ) (b : ℕ) :
    Separated (family hd hg 1 b) := by
  intro ε he
  obtain ⟨c,hc,k⟩ := bounded_size d hg he b
  refine ⟨c,hc,?_⟩
  intro v hv
  change Sample d 1 b at v
  have e : Fintype.card v.X ≤ b := by
    have t : Fintype.card v.X ≤ Fintype.card (multiples 1 v.X) :=
      Fintype.card_le_of_injective (fun x : v.X =>
        ⟨x,(mem_multiples _ _).mpr ⟨x,one_smul ℕ _⟩⟩) (fun _ _ h => congrArg Subtype.val h)
    exact t.trans v.cap
  exact k v.X e v.torsion v.f v.unit hv

def sectionSample (A : X →+ Y) (z : X) (f : X → ℂ) (hx : ∀ x:X,d • x=0)
    (h : Fintype.card (multiples n A.ker)≤b) : Sample d n b where
  X := A.ker
  f := pure (piece A z f)
  unit := pure_mass _
  cap := h
  torsion t := Subtype.ext (hx t.val)

theorem as_section (hd : 2≤d) (hg : 0<γ) (A : X →+ Y) (z : X)
    (onto : Function.Surjective A) (hx : ∀ x:X,d • x=0) (hf : mass f=1)
    (h : Fintype.card (multiples n A.ker)≤b) :
    portion A z f * (family hd hg n b).rate (sectionSample A z f hx h) ≤ fee γ*rate d γ f :=
  piece_cost A z onto hg hf

end
end AbelPauli
#print axioms AbelPauli.base_case
